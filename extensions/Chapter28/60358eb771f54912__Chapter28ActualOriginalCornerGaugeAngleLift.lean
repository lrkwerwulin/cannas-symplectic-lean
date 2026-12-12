import CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth
import CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualSignedMixedGaugeRead
open CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Aᶜ" => ((J→Complex)×(I→Complex))
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Y" => ActualMixedMomentCoordinates J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The finite integral marking orders the active coordinates first;
this is a read of the two existing complex families, not a new gauge. -/
def actualStockCornerAngleRead (a:Aᶜ) : (I⊕J)→Complex := Sum.elim a.2 a.1

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- Period-one exponential into the exact free/active pair torus. -/
def actualStockCornerPairPeriodExp (v:Uᵃ) : P :=
  (actualStockPeriodExp (v ∘ Sum.inr),actualStockPeriodExp (v ∘ Sum.inl))

omit [Fintype I] [Fintype J] [DecidableEq I] in
@[simp] theorem actualStockCornerAngleRead_gauge_norm (g:P) (i:I⊕J) :
    ‖actualStockCornerAngleRead (actualStockPairGaugeComplexRead g) i‖=1 := by
  cases i with
  | inl i => exact Circle.norm_coe (g.2 i)
  | inr j => exact Circle.norm_coe (g.1 j)

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The scalar reconstruction on each existing circle is equivalent
 to reconstruction of the literal pair-group element. -/
theorem actualStockCornerPairPeriodExp_reconstruct (g h:P) (v:Uᵃ)
    (he:∀i:I⊕J,actualStockCornerAngleRead (actualStockPairGaugeComplexRead g) i*
      (Circle.exp (2*Real.pi*v i):Complex)=actualStockCornerAngleRead (actualStockPairGaugeComplexRead h) i) :
    g*actualStockCornerPairPeriodExp v=h := by
  refine Prod.ext (funext ?_) (funext ?_)
  · intro j
    apply Circle.ext
    exact he (Sum.inr j)
  · intro i
    apply Circle.ext
    exact he (Sum.inl i)

/-- An actual period-one lift on a real relative neighborhood of
an attained moment, with exact reconstruction of the already existing
stock gauge and the actual within derivative in its fixed coordinates.
The lift is centered at zero and only its relative domain is claimed. -/
def ActualStockCornerPeriodOneLift
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (m:X→V) (k:actualStockGaugePairMomentImage δ m→P) (ν:V) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  p.2=0 ∧ ∃r>0, let C₀ := closedBall p.1 r
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) C₀ r
    p∈Q ∧ actualJointSignedBox (ActualCollapsedIndex S) C₀ r⊆actualStockSignedGaugeWindow S s δ ∧
    MapsTo Rₘ Q Yₘ ∧ ∃ε>0, let U := ball p ε∩Q
    ∃(a:Y S→(I⊕J)→Complex) (ℓ:Y S→Uᵃ),
      ContDiffOn ℝ ∞ a Q ∧ ℓ p=0 ∧ ContDiffOn ℝ ∞ ℓ U ∧
      (∀u∈Q,∀hu:Rₘ u∈Yₘ,a u=actualStockCornerAngleRead (actualStockPairGaugeComplexRead (k ⟨Rₘ u,hu⟩))) ∧
      (∀u∈U,∀(hu:Rₘ u∈Yₘ)(h₀:ν∈Yₘ),k ⟨ν,h₀⟩*actualStockCornerPairPeriodExp (ℓ u)=k ⟨Rₘ u,hu⟩) ∧
      ∀u∈U,∀i:I⊕J,HasFDerivWithinAt (fun q↦ℓ q i)
        (actualPeriodOneAngleDifferential (a u i) (fderivWithin ℝ (fun q↦a q i) U u)) U u

theorem actualStockCornerPeriodOneLift_ofCornerSmooth
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (m:X→V) (k:actualStockGaugePairMomentImage δ m→P) (ν:V)
    (h:ActualStockMomentGaugeCornerSmooth S R c s δ m k ν) :
    ActualStockCornerPeriodOneLift S R c s δ m k ν := by
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  obtain ⟨hZero,r,hr,hSig,hMap,_hNbr,a₀,ha₀,he₀⟩ := h
  let C₀ := closedBall p.1 r
  let Q := actualJointSquaredBox (ActualCollapsedIndex S) C₀ r
  have hQ : p∈Q := by
    refine ⟨mem_closedBall_self hr.le,?_⟩
    rw [hZero]
    exact (CannasHarness.Chapter28ActualFiniteRadiusBoxes.actualIntervalProduct_mem _ _ _).mpr
      (fun i↦by exact ⟨le_rfl,sq_nonneg r⟩)
  let a : Y S→(I⊕J)→Complex := fun q↦actualStockCornerAngleRead (a₀ q)
  have ha : ContDiffOn ℝ ∞ a Q := by
    apply contDiffOn_pi.mpr
    intro i
    cases i with
    | inl i => exact (contDiffOn_pi.mp (contDiff_snd.comp_contDiffOn ha₀)) i
    | inr j => exact (contDiffOn_pi.mp (contDiff_fst.comp_contDiffOn ha₀)) j
  have he (u:Y S) (hu:u∈Q) (hq:Rₘ u∈Yₘ) :
      a u=actualStockCornerAngleRead (actualStockPairGaugeComplexRead (k ⟨Rₘ u,hq⟩)) :=
    congrArg actualStockCornerAngleRead (he₀ u hu hq)
  have hN (u:Y S) (hu:u∈Q) (i:I⊕J) : ‖a u i‖=1 := by
    rw [he u hu (hMap hu)]
    exact actualStockCornerAngleRead_gauge_norm _ _
  obtain ⟨ε,hε,hPos⟩ := cornerPhaseRatio_exists_repositive_relative_ball a Q p ha hQ hN
  let U := ball p ε∩Q
  let ℓ := cornerPeriodOneLift a p
  have hl : ContDiffOn ℝ ∞ ℓ U := cornerPeriodOneLift_smoothOn a Q p ha U inter_subset_right hPos
  refine ⟨hZero,r,hr,hQ,hSig,hMap,ε,hε,a,ℓ,ha,cornerPeriodOneLift_self a p ?_,hl,he,?_,?_⟩
  · intro i hi
    have hn := hN p hQ i
    rw [hi,norm_zero] at hn
    exact zero_ne_one hn
  · intro u hu hq h₀
    have hp : Rₘ p=ν := actualStockMixedMomentRead_encode S R c ν
    have hE : (⟨Rₘ p,hMap hQ⟩:Yₘ)=⟨ν,h₀⟩ := Subtype.ext hp
    have hae := he p hQ (hMap hQ)
    rw [hE] at hae
    apply actualStockCornerPairPeriodExp_reconstruct
    intro i
    rw [←hae,←he u hu.2 hq]
    exact cornerPeriodOneLift_reconstruct a p u i (hN p hQ i) (hN u hu.2 i)
  · intro u hu i
    have hB := ((contDiffOn_pi.mp (ha.mono inter_subset_right) i).differentiableOn (by simp)) u hu
    exact cornerPeriodOneLift_hasFDerivWithinAt a p u i U _ hB.hasFDerivWithinAt
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hPos u hu i)))

#print axioms actualStockCornerPairPeriodExp_reconstruct
#print axioms actualStockCornerPeriodOneLift_ofCornerSmooth
end CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
