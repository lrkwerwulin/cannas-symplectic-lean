import CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
import CannasHarness.Chapter28ActualOriginalMixedCornerGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualGaugeCornerRegularMeridian
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalMixedCornerGeometry
open CannasHarness.Chapter28ActualSignedMixedGaugeRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype N] in
/-- The true relative corner box has dense nonempty interior in
the ambient affine coordinates, even when every selected slot
vanishes at the anchor. There is no lower half-window extension. -/
theorem actualGaugeCornerBox_dense_interior (S:Finset I) (p:Y S) (r ε:ℝ) (hr:0<r) (he:0<ε)
    (hp:p.2=0) :
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let U := ball p ε∩Q
    Convex ℝ U ∧ (interior U).Nonempty ∧ U⊆closure (interior U) ∧ UniqueDiffOn ℝ U := by
  intro Q U
  let K := ActualCollapsedIndex S
  have hball : (interior (closedBall p.1 r)).Nonempty :=
    ⟨p.1,ball_subset_interior_closedBall (mem_ball_self hr)⟩
  have hQ : (interior Q).Nonempty := by
    change (interior (closedBall p.1 r×ˢactualIntervalProduct K 0 (r^2))).Nonempty
    rw [interior_prod_eq]
    exact hball.prod (actualIntervalProduct_interior K _ _ (pow_pos hr 2))
  have hCvQ : Convex ℝ Q := (convex_closedBall _ _).prod (actualIntervalProduct_convex K _ _)
  have hpQ : p∈Q := by
    refine ⟨mem_closedBall_self hr.le,?_⟩
    rw [hp]
    exact (actualIntervalProduct_mem _ _ _).mpr (fun i↦by exact ⟨le_rfl,sq_nonneg r⟩)
  have hQClosure : p∈closure (interior Q) := by
    rw [hCvQ.closure_interior_eq_closure_of_nonempty_interior hQ]
    exact subset_closure hpQ
  have hEq : interior U=ball p ε∩interior Q := by
    change interior (ball p ε∩Q)=_
    rw [interior_inter,isOpen_ball.interior_eq]
  have hpU : p∈closure (interior U) := by
    rw [hEq]
    exact isOpen_ball.inter_closure ⟨mem_ball_self he,hQClosure⟩
  have hNU : (interior U).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,closure_empty] at hpU
    exact hpU
  have hCvU : Convex ℝ U := (convex_ball _ _).inter hCvQ
  refine ⟨hCvU,hNU,?_,uniqueDiffOn_convex hCvU hNU⟩
  rw [hCvU.closure_interior_eq_closure_of_nonempty_interior hNU]
  exact subset_closure

omit [Fintype N] in
theorem actualGaugeCornerBox_interior_selected_positive (S:Finset I) (b:ActualMixedMomentParameters J S)
    (r:ℝ) (x:Y S) (hx:x∈interior (actualJointSquaredBox (ActualCollapsedIndex S) (closedBall b r) r)) :
    ∀i:ActualCollapsedIndex S,0<x.2 i := by
  change x∈interior (closedBall b r×ˢactualIntervalProduct (ActualCollapsedIndex S) 0 (r^2)) at hx
  rw [interior_prod_eq] at hx
  have h := hx.2
  rw [actualIntervalProduct,interior_pi_set finite_univ] at h
  intro i
  have hi : x.2 i∈interior (Icc (0:ℝ) (r^2)) := h i (mem_univ i)
  rw [interior_Icc] at hi
  exact hi.1

omit [Fintype N] in
theorem actualJointRootRead_contDiffOn_positive (S:Finset I) :
    ContDiffOn ℝ ∞ (actualJointRootRead : Y S→Y S)
      {x:Y S|∀i:ActualCollapsedIndex S,0<x.2 i} := by
  apply contDiff_fst.contDiffOn.prodMk
  apply contDiffOn_pi.mpr
  intro i x hx
  have h : ContDiff ℝ ∞ (fun q:Y S↦q.2 i) := (contDiff_apply ℝ ℝ i).comp contDiff_snd
  exact (Real.contDiffAt_sqrt (hx i).ne').comp_contDiffWithinAt x h.contDiffAt.contDiffWithinAt

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The actual meridian after simultaneous roots is a true smooth
local right inverse of the *physical encoded moment* on the open
positive interior. Its image is proved to lie in the original
unchanged overlap using the full signed-box witness. -/
theorem actualGaugeCornerRegularMeridian_section
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (B:Basis (I⊕J) ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ)) (H:Subgroup G) (χ:H≃*C)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:T) (hD:δ.source⊆A.nativeChart.source) (S:Finset I)
    (p:Y S) (r ε:ℝ) (hr:0<r)
    (hS:let c := μ (A.nativeChart (1,0))
      let s:=actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
      actualJointSignedBox (ActualCollapsedIndex S) (closedBall p.1 r) r⊆actualStockSignedGaugeWindow S s δ) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    let Z := actualStockMixedMeridian S s ∘ actualJointRootRead
    let e := A.nativeChart ∘ Z
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let O := interior (ball p ε∩Q)
    MapsTo Z O δ.source ∧ ContMDiffOn 𝓘(ℝ,Y S) Iₘ ∞ e O ∧
      EqOn (actualStockMixedMomentEncode S R c ∘ μ ∘ e) id O := by
  intro c s Z e Q O
  have hQ : O⊆Q := interior_subset.trans inter_subset_right
  have hR (u:Y S) (hu:u∈O) : actualJointRootRead u∈actualStockSignedGaugeWindow S s δ :=
    hS (actualJointRootRead_mapsTo _ _ hr.le (hQ hu))
  have hPos (u:Y S) (hu:u∈O) (i:ActualCollapsedIndex S) : 0<u.2 i :=
    actualGaugeCornerBox_interior_selected_positive S p.1 r u (interior_mono inter_subset_right hu) i
  have hZ : MapsTo Z O δ.source := fun u hu↦(hR u hu).2
  have hH : ContDiffOn ℝ ∞ (actualJointRootRead : Y S→Y S) O :=
    (actualJointRootRead_contDiffOn_positive S).mono (fun u hu↦hPos u hu)
  have hK : ContMDiffOn 𝓘(ℝ,Y S) Iₓ ∞ Z O :=
    (actualStockMixedMeridian_smoothOn S s).comp hH.contMDiffOn (fun u hu↦(hR u hu).1)
  refine ⟨hZ,A.nativeChart.contMDiffOn.comp hK (hZ.mono_right hD),?_⟩
  intro u hu
  have hm := actualOriginalMixedMeridian_moment_root ψ μ B R H χ A S u (hR u hu).1
    (fun i↦(hPos u hu i).le) (hD (hZ hu))
  exact (congrArg (actualStockMixedMomentEncode S R c) hm).trans
    (actualStockMixedMomentEncode_read S R c u)

#print axioms actualGaugeCornerBox_dense_interior
#print axioms actualGaugeCornerBox_interior_selected_positive
#print axioms actualJointRootRead_contDiffOn_positive
#print axioms actualGaugeCornerRegularMeridian_section
end CannasHarness.Chapter28ActualGaugeCornerRegularMeridian
