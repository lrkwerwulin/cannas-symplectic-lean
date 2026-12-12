import CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
import CannasHarness.Chapter28ActualStockAxisPhaseDensity

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockGlobalAxisPhase
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualOriginalSignedChartSelectedOverlapPhase
open CannasHarness.Chapter28ActualStockAxisPhaseDensity
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iℂ" => 𝓘(ℝ,Complex)
local notation "K" => fun i:I↦({j:I // j≠i}→Complex)
local notation "Pₐ" => StockSelectedAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- The open set where the actual angular chart is read. Nothing is
replaced by the angular chart of a different transition. -/
def actualStockAxisReadingOpen (l:L) : Set X :=
  Prod.fst ⁻¹' (actualStockAxisAngleChart l).source

omit [Fintype I] [DecidableEq I] in
theorem actualStockAxisReadingOpen_isOpen (l:L) :
    IsOpen (actualStockAxisReadingOpen (I:=I) l) :=
  (actualStockAxisAngleChart l).open_source.preimage continuous_fst

omit [Fintype I] [DecidableEq I] in
theorem actualStockAxisReadingOpen_center (x:X) :
    x∈actualStockAxisReadingOpen x.1 :=
  mem_chart_source D x.1

omit [Fintype I] in
theorem actualStockNativeAxisInsert_ofRead (i:I) (l:L) (x:X)
    (hx:x∈actualStockAxisReadingOpen l) :
    actualStockNativeAxisInsert i l (actualStockAxisParameterRead i l x,x.2.2 i)=x := by
  apply Prod.ext
  · exact (actualStockAxisAngleChart l).left_inv hx
  · refine Prod.ext rfl ?_
    funext j
    by_cases h:j=i
    · subst j
      exact actualStockSelectedAxisJoin_selected i _ _
    · exact actualStockSelectedAxisJoin_other h _ _

theorem actualStockAxisParameterRead_smoothOn (i:I) (l:L) :
    ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i) ∞ (actualStockAxisParameterRead i l) (actualStockAxisReadingOpen l) := by
  have hAngle : ContMDiff Iₓ Iᴸ ∞ (@Prod.fst L (F×W)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hModel : ContMDiff Iₓ 𝓘(ℝ,F×W) ∞ (@Prod.snd L (F×W)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have ha : ContMDiffOn Iₓ Iᴸ ∞ (fun x:X↦actualStockAxisAngleChart l x.1)
      (actualStockAxisReadingOpen l) :=
    (actualStockAxisAngleChart l).contMDiffOn_toFun.comp hAngle.contMDiffOn (fun _ h↦h)
  let P : W→L[ℝ]K i := ContinuousLinearMap.pi fun j: {j:I // j≠i}↦
    ContinuousLinearMap.proj (R:=ℝ) j.val
  let q : (F×W)→L[ℝ](F×K i) := (ContinuousLinearMap.id ℝ F).prodMap P
  have hq : ContMDiff Iₓ 𝓘(ℝ,F×K i) ∞ (fun x:X↦q x.2) := q.contDiff.contMDiff.comp hModel
  change ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i) ∞
    (fun x:X↦(actualStockAxisAngleChart l x.1,q x.2)) (actualStockAxisReadingOpen l)
  exact ha.prodMk_space hq.contMDiffOn

def actualStockAxisPartialRead (i:I) (l:L) (x:X) : Pₐ i × Complex :=
  (actualStockAxisParameterRead i l x,x.2.2 i)

def actualStockAxisSquareRead (i:I) (l:L) (x:X) : Pₐ i × ℝ :=
  (actualStockAxisParameterRead i l x,‖x.2.2 i‖^2)

theorem actualStockAxisPartialRead_smoothOn (i:I) (l:L) :
    ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i × Complex) ∞ (actualStockAxisPartialRead i l)
      (actualStockAxisReadingOpen l) := by
  change ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i × Complex) ∞
    (fun x:X↦(actualStockAxisParameterRead i l x,x.2.2 i)) (actualStockAxisReadingOpen l)
  exact (actualStockAxisParameterRead_smoothOn i l).prodMk_space
      (actualStockNativeAxisEvaluation_smooth (J:=J) i).contMDiffOn

theorem actualComplexRadiusSquare_smooth :
    ContDiff ℝ ∞ (fun z:Complex↦‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem actualStockAxisSquareRead_smoothOn (i:I) (l:L) :
    ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i × ℝ) ∞ (actualStockAxisSquareRead i l)
      (actualStockAxisReadingOpen l) := by
  change ContMDiffOn Iₓ 𝓘(ℝ,Pₐ i × ℝ) ∞
    (fun x:X↦(actualStockAxisParameterRead i l x,((fun z:Complex↦‖z‖^2)∘fun y:X↦y.2.2 i) x))
    (actualStockAxisReadingOpen l)
  exact (actualStockAxisParameterRead_smoothOn i l).prodMk_space
      (actualComplexRadiusSquare_smooth.contMDiff.comp
        (actualStockNativeAxisEvaluation_smooth (J:=J) i)).contMDiffOn

omit [DecidableEq I] in
/-- A genuine stock phase is smooth on the named actual domain and
is a unit complex factor for the selected true output component. -/
def ActualStockAxisPhaseOn (δ:PartialDiffeomorph Iₓ Iₓ X X ∞)
    (i:I) (U:Set X) (a:X→Complex) : Prop :=
  ContMDiffOn Iₓ Iℂ ∞ a U ∧
    ∀x∈U,‖a x‖=1 ∧ (δ x).2.2 i=x.2.2 i*a x

/-- On an actual collapsed neighborhood, pull the previously
constructed squared-radius phase back by the genuinely smooth
native read. The image condition uses the inverse of that same
angular chart, not a hidden extension of the phase to negatives. -/
theorem exists_actualStockAxisPhase_onCollapsedOpen
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I)
    (hRot:∀x∈δ.source,∀a:Circle,actualStockSingleRotate i a x∈δ.source ∧
      δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x))
    (hRad:∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖)
    (x₀:X) (hx₀:x₀∈δ.source) (hZero:x₀.2.2 i=0) :
    ∃U:Set X,IsOpen U ∧ x₀∈U ∧ U⊆δ.source ∧ ∃a,ActualStockAxisPhaseOn δ i U a := by
  let l := x₀.1
  let p := actualStockAxisParameterRead i l x₀
  let T := actualStockAxisReadingOpen (I:=I) l
  let K₀ := actualStockNativeAxisInsert i l
  let ρ := actualStockAxisPartialRead i l
  let σ := actualStockAxisSquareRead i l
  obtain ⟨r,hr,_,hK,a,ha,hUnit,hFact,_⟩ :=
    exists_actualStockNativeSelectedAxisPhase δ i hRot hRad x₀ hx₀ hZero
  let B := ball p r×ˢball (0:Complex) r
  let C := complexRadiusBox (closedBall p r) r
  let Q := squaredRadiusBox (closedBall p r) r
  let U := T ∩ ρ ⁻¹' B
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  have hT : IsOpen T := actualStockAxisReadingOpen_isOpen l
  have hρ : ContinuousOn ρ T := (actualStockAxisPartialRead_smoothOn i l).continuousOn
  have hO : IsOpen U := hρ.isOpen_inter_preimage hT hB
  have hM : MapsTo ρ U C := fun _ hx↦⟨ball_subset_closedBall hx.2.1,ball_subset_closedBall hx.2.2⟩
  have hI (x:X) (hx:x∈U) : K₀ (ρ x)=x := actualStockNativeAxisInsert_ofRead i l x hx.1
  have hS : U⊆δ.source := by
    intro x hx
    exact hI x hx ▸ hK (hM hx)
  have hp : x₀∈U := by
    refine ⟨actualStockAxisReadingOpen_center x₀,?_⟩
    change (p,x₀.2.2 i)∈B
    rw [hZero]
    exact ⟨mem_ball_self hr,mem_ball_self hr⟩
  refine ⟨U,hO,hp,hS,a∘σ,?_,?_⟩
  · exact ha.contMDiffOn.comp ((actualStockAxisSquareRead_smoothOn i l).mono inter_subset_left)
      (fun x hx↦(hFact (ρ x) (hM hx)).1)
  · intro x hx
    obtain ⟨hQ,hF⟩ := hFact (ρ x) (hM hx)
    refine ⟨hUnit (σ x) hQ,?_⟩
    change (δ (K₀ (ρ x))).2.2 i=x.2.2 i*(a∘σ) x at hF
    exact (congrArg (fun z:X↦(δ z).2.2 i) (hI x hx)).symm.trans hF

omit [DecidableEq I] in
/-- On the genuine uncollapsed open region the same smooth phase
is literally division in that actual complex slot. -/
theorem actualStockAxisPhase_onNonzeroOpen
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I)
    (hRad:∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖) :
    let U := δ.source ∩ {x:X | x.2.2 i≠0}
    IsOpen U ∧ ActualStockAxisPhaseOn δ i U (fun x↦(δ x).2.2 i / x.2.2 i) := by
  intro U
  have hs := actualStockNativeAxisEvaluation_smooth (J:=J) i
  have hO : IsOpen {x:X | x.2.2 i≠0} :=
    (isClosed_singleton (x:=(0:Complex))).isOpen_compl.preimage hs.continuous
  refine ⟨δ.open_source.inter hO,?_,?_⟩
  · let V : Set (Complex×Complex) := {z | z.2≠0}
    have hf : ContDiff ℝ ∞ (@Prod.fst Complex Complex) := contDiff_fst
    have hg : ContDiff ℝ ∞ (@Prod.snd Complex Complex) := contDiff_snd
    have hd : ContDiffOn ℝ ∞ (fun z:Complex×Complex↦z.1*z.2⁻¹) V :=
      hf.contDiffOn.mul (hg.contDiffOn.inv (fun _ h↦h))
    have hPair : ContMDiffOn Iₓ 𝓘(ℝ,Complex×Complex) ∞
        (fun x:X↦((δ x).2.2 i,x.2.2 i)) U := by
      exact ((hs.comp_contMDiffOn δ.contMDiffOn_toFun).mono (show U⊆δ.source from inter_subset_left)).prodMk_space
          (hs.contMDiffOn:ContMDiffOn Iₓ Iℂ ∞ (fun x:X↦x.2.2 i) U)
    simp only [div_eq_mul_inv]
    change ContMDiffOn Iₓ Iℂ ∞
      ((fun z:Complex×Complex↦z.1*z.2⁻¹)∘fun x:X↦((δ x).2.2 i,x.2.2 i)) U
    exact hd.contMDiffOn.comp hPair (fun _ h↦h.2)
  · intro x hx
    refine ⟨?_,?_⟩
    · rw [norm_div,hRad x hx.1,div_self (norm_ne_zero_iff.mpr hx.2)]
    · rw [mul_comm,div_mul_cancel₀ _ hx.2]

/-- Local genuine stock phases agree on an actual open
intersection, including zero, hence assemble to a smooth phase on
the entire true source of the given transition. -/
theorem exists_actualStockAxisPhase_onEntireSource
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I)
    (hRot:∀x∈δ.source,∀a:Circle,actualStockSingleRotate i a x∈δ.source ∧
      δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x))
    (hRad:∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖) :
    ∃a,ActualStockAxisPhaseOn δ i δ.source a := by
  classical
  have hL (x:X) (hx:x∈δ.source) :
      ∃U:Set X,∃a:X→Complex,
        IsOpen U ∧ x∈U ∧ U⊆δ.source ∧ ActualStockAxisPhaseOn δ i U a := by
    by_cases hz:x.2.2 i=0
    · obtain ⟨U,hU,hxU,hUS,a,hA⟩ := exists_actualStockAxisPhase_onCollapsedOpen δ i hRot hRad x hx hz
      exact ⟨U,a,hU,hxU,hUS,hA⟩
    · have hh := actualStockAxisPhase_onNonzeroOpen δ i hRad
      exact ⟨_,_,hh.1,⟨hx,hz⟩,inter_subset_left,hh.2⟩
  choose U a hO hM hS hA using hL
  let A : X→Complex := fun x↦if hx:x∈δ.source then a x hx x else 1
  have hE (x:X) (hx:x∈δ.source) : EqOn A (a x hx) (U x hx) := by
    intro y hy
    have hy' := hS x hx hy
    have he := actualStockAxisFactor_unique (J:=J) i ((hO x hx).inter (hO y hy'))
      (fun z:X↦(δ z).2.2 i) (a x hx) (a y hy')
      ((hA x hx).1.continuousOn.mono inter_subset_left)
      ((hA y hy').1.continuousOn.mono inter_subset_right)
      (fun z hz↦((hA x hx).2 z hz.1).2)
      (fun z hz↦((hA y hy').2 z hz.2).2)
    change (if h:y∈δ.source then a y h y else 1)=a x hx y
    rw [dif_pos hy']
    exact (he (show y∈U x hx ∩ U y hy' from ⟨hy,hM y hy'⟩)).symm
  refine ⟨A,?_,?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    intro x hx
    exact ⟨U x hx,hO x hx,hM x hx,
      (hA x hx).1.congr_mono (fun y hy↦hE x hx hy.2) inter_subset_right⟩
  · intro x hx
    rw [hE x hx (hM x hx)]
    exact (hA x hx).2 x (hM x hx)

#print axioms actualStockNativeAxisInsert_ofRead
#print axioms actualStockAxisPartialRead_smoothOn
#print axioms actualStockAxisSquareRead_smoothOn
#print axioms exists_actualStockAxisPhase_onCollapsedOpen
#print axioms actualStockAxisPhase_onNonzeroOpen
#print axioms exists_actualStockAxisPhase_onEntireSource
end CannasHarness.Chapter28ActualStockGlobalAxisPhase
