import CannasHarness.Chapter30ActualLinearRealRechart
import CannasHarness.Chapter30ActualNativeMarkedAtlasAdapter

/-! A singleton original finite product phase is marked by its
actual constant stock-circle map. The real model is chosen by
the original period-one phase jet; its marking gain is literally
one, not an arbitrary scalar or a replacement original group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5550000
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRankOneRechart
open Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet CannasHarness.Chapter28ActualStockPeriodActionJet

variable {I : Type} [Fintype I] [Unique I]
local notation "G" => (I→Circle)
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "ID" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "J" => (actualStockMarkedPhaseJet (I:=I))
local notation "B" => (actualStockMarkedPhaseBasis (I:=I))
local instance actualRankOneOriginalPeriodProductCharts : ChartedSpace D G :=
  standardCircleProductChartedSpace I

def actualRankOneStockProductMark : Diffeomorph IC ID Circle G ∞ where
  toFun g _ := g
  invFun g := g default
  left_inv _ := rfl
  right_inv g := funext fun i=>congrArg g (Subsingleton.elim (default:I) i)
  contMDiff_toFun := standardCircleProduct_contMDiff_of_coords I IC _
    (fun _=>contMDiff_id)
  contMDiff_invFun := standardCircleProduct_eval_contMDiff I default

/-- Exact scalar model of the original Lie space: first invert
the original *native* period-one derivative; then evaluate its
single original marked coordinate. -/
def actualRankOneMarkedRealLinearEquiv : D≃L[ℝ]ℝ :=
  (J).symm.trans (ContinuousLinearEquiv.funUnique I ℝ ℝ)

theorem actual_rank_one_marked_real_on_phase_jet (v : V) :
    actualRankOneMarkedRealLinearEquiv (I:=I) (J v)=v default := by
  change ((J).symm (J v)) default=v default
  rw [(J).symm_apply_apply]

theorem actual_rank_one_original_marked_basis :
    B default=J (fun _ : I=>1) := by
  classical
  have hs : ((Pi.basisFun ℝ I) (default:I) : V)=(fun _ : I=>1) := by
    funext i
    have hi : i=(default:I) := Subsingleton.elim _ _
    subst i
    simp [Pi.basisFun_apply]
  change (J) ((Pi.basisFun ℝ I) default)=(J) (fun _ : I=>1)
  exact congrArg (J) hs

theorem actual_rank_one_marked_basis_real_one :
    actualRankOneMarkedRealLinearEquiv (I:=I) (B default)=1 := by
  rw [actual_rank_one_original_marked_basis,actual_rank_one_marked_real_on_phase_jet]

@[reducible]
def actualRankOneOriginalRealCharts : ChartedSpace ℝ G :=
  actualLinearRechartedSpace (X:=G) (actualRankOneMarkedRealLinearEquiv (I:=I))

theorem actual_rank_one_original_real_isManifold :
    letI := actualRankOneOriginalRealCharts (I:=I)
    IsManifold IR ∞ G := by
  letI := standardCircleProductIsManifold I
  exact actual_linear_recharted_isManifold (X:=G) (actualRankOneMarkedRealLinearEquiv (I:=I))

def actualRankOneRealRechart :
    letI := actualRankOneOriginalRealCharts (I:=I)
    Diffeomorph ID IR G G ∞ :=
  actualLinearRechartDiffeomorph (X:=G) (actualRankOneMarkedRealLinearEquiv (I:=I))

def actualRankOneOriginalBookMark :
    letI := actualRankOneOriginalRealCharts (I:=I)
    Diffeomorph IC IR Circle G ∞ := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  exact (actualRankOneStockProductMark (I:=I)).trans (actualRankOneRealRechart (I:=I))

theorem actual_rank_one_original_book_mark_mul (g h : Circle) :
    letI := actualRankOneOriginalRealCharts (I:=I)
    actualRankOneOriginalBookMark (I:=I) (g*h)=
      actualRankOneOriginalBookMark (I:=I) g * actualRankOneOriginalBookMark (I:=I) h := rfl

/-- The genuine stock book period-one curve in the old phase
model has exactly the original generator of the marked basis. -/
theorem actual_rank_one_stock_mark_period_jet :
    (mfderiv IR ID (fun t : ℝ=>actualRankOneStockProductMark (I:=I) (actualBookCircleExp t)) 0 :
      ℝ→L[ℝ]D) (1:ℝ)=B default := by
  let C := (ContinuousLinearEquiv.funUnique I ℝ ℝ).symm.toContinuousLinearMap
  let e : V→G := actualStockPeriodExp
  let f : ℝ→G := fun t=>actualRankOneStockProductMark (I:=I) (actualBookCircleExp t)
  have he : f=e∘C := rfl
  have hC : HasMFDerivAt IR IV (C : ℝ→V) 0 C := C.hasFDerivAt.hasMFDerivAt
  have hE : HasMFDerivAt IV ID e (C 0) (J).toContinuousLinearMap := by
    rw [map_zero]
    exact ((actualStockPeriodExp_native_smooth (K:=I)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hE.comp (0:ℝ) hC).mfderiv
  change (mfderiv IR ID (e∘C) 0 : ℝ→L[ℝ]D)=(J).toContinuousLinearMap.comp C at h
  change (mfderiv IR ID f 0 : ℝ→L[ℝ]D) (1:ℝ)=B default
  rw [he,h,actual_rank_one_original_marked_basis]
  rfl

theorem actual_rank_one_original_book_mark_gain_one :
    letI := actualRankOneOriginalRealCharts (I:=I)
    bookNativeMarkGain (actualRankOneOriginalBookMark (I:=I))=1 := by
  letI := actualRankOneOriginalRealCharts (I:=I)
  let j := actualRankOneOriginalBookMark (I:=I)
  let d := actualRankOneRealRechart (I:=I)
  let e : ℝ→G := fun t=>actualRankOneStockProductMark (I:=I) (actualBookCircleExp t)
  let a := actualRankOneMarkedRealLinearEquiv (I:=I)
  have he : ContMDiff IR ID ∞ e :=
    (actualRankOneStockProductMark (I:=I)).contMDiff.comp actual_book_circle_exp_smooth
  have hh := mfderiv_comp (0:ℝ) (d.contMDiff.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  have hD : (mfderiv ID IR d (e 0) : D→L[ℝ]ℝ)=a.toContinuousLinearMap :=
    actual_linear_rechart_mfderiv a (e 0)
  have h := congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1) hh
  change (mfderiv IR IR (j∘actualBookCircleExp) 0 : ℝ→L[ℝ]ℝ) (1:ℝ)=
    (mfderiv ID IR d (e 0) : D→L[ℝ]ℝ) ((mfderiv IR ID e 0 : ℝ→L[ℝ]D) (1:ℝ)) at h
  rw [hD,show (mfderiv IR ID e 0 : ℝ→L[ℝ]D) (1:ℝ)=B default from actual_rank_one_stock_mark_period_jet] at h
  exact (book_native_mark_gain_exp_jet j).symm.trans (h.trans actual_rank_one_marked_basis_real_one)

section Moment
variable {M : Type*}

/-- Evaluate the original marked dual coordinate at its actual
period-one generator. This is the physical scalar clock. -/
def actualRankOneOriginalPhysicalMoment (μ : M→(D→L[ℝ]ℝ)) (x : M) : ℝ :=
  μ x (B default)

theorem actual_rank_one_original_physical_level_iff
    (μ : M→(D→L[ℝ]ℝ)) (c : D→L[ℝ]ℝ) (x : M) :
    μ x=c ↔ actualRankOneOriginalPhysicalMoment μ x=c (B default) := by
  constructor
  · intro h
    exact congrArg (fun j : D→L[ℝ]ℝ=>j (B default)) h
  · intro h
    have he : (μ x).toLinearMap=c.toLinearMap := by
      apply (B).ext
      intro i
      have hi : i=(default:I) := Subsingleton.elim _ _
      rw [hi]
      exact h
    ext v
    exact DFunLike.congr_fun he v
end Moment

#print axioms actualRankOneStockProductMark
#print axioms actual_rank_one_original_real_isManifold
#print axioms actual_rank_one_original_book_mark_mul
#print axioms actual_rank_one_stock_mark_period_jet
#print axioms actual_rank_one_original_book_mark_gain_one
#print axioms actual_rank_one_original_physical_level_iff
end CannasHarness.Smooth.Ch30ActualRankOneRechart
