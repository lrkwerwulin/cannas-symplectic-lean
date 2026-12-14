import CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets
open CannasHarness.Chapter28NativeCyclicStratumOverlaps
open CannasHarness.Chapter28NativeCyclicStratumWindowManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompleteSpace E] [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- Test the exact constructed native window and literal inclusion
on an actual proper order-two point of the original circle action. -/
theorem raw_actual_book_order_two_native_window_and_jet (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z 2) :
    ∃ A : ActualCyclicStratumChart (E:=E) (S z 2) (actualBookRationalOrbitMap z 1 2) p,
      p ∈ A.chart.source ∧
      HasMFDerivAt 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z 2 p) IE
        (cyclicStratumActualParameter A) 0 (Submodule.subtypeL (ActualBookProperOrderLinearModel (E:=E) z 2 p)) ∧
      (letI := cyclicStratumWindowChartedSpace A
       IsManifold 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z 2 p) ∞ A.chart.source ∧
       ContMDiff 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z 2 p) IE ∞
         (fun r : A.chart.source ↦ ((r:S z 2):M))) := by
  obtain ⟨A⟩ := exists_actualBookCircleProperOrderNativeChart z 2 (by decide) hAct p
  exact ⟨A,A.center_chart,cyclicStratumActualParameter_hasMFDerivAt A,
    cyclicStratumWindow_isManifold A,cyclicStratumWindow_inclusion_contMDiff A⟩

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E] [T2Space M] [CompactSpace M] in
/-- Regression for the actual original stratum point lying in two
literal charts, not a supplied invertible transition derivative. -/
theorem raw_actual_book_proper_order_overlap_jet_equivalence (z : Fin n → ℤ) (m : ℕ)
    (p q : S z m)
    (A : ActualCyclicStratumChart (E:=E) (S z m) (actualBookRationalOrbitMap z 1 m) p)
    (B : ActualCyclicStratumChart (E:=E) (S z m) (actualBookRationalOrbitMap z 1 m) q)
    (hq : q ∈ A.chart.source) :
    ∃ L : ActualBookProperOrderLinearModel (E:=E) z m p ≃L[ℝ] ActualBookProperOrderLinearModel (E:=E) z m q,
      HasFDerivAt (cyclicStratumTransition A B) L.toContinuousLinearMap (A.chart q) ∧
      HasFDerivAt (cyclicStratumTransition A B).symm L.symm.toContinuousLinearMap 0 := by
  have hS : A.chart q ∈ (cyclicStratumTransition A B).source := by
    apply (cyclicStratumTransition_source_iff A B _).mpr
    refine ⟨A.chart.map_source hq,?_⟩
    rw [A.chart.left_inv hq]
    exact B.center_chart
  obtain ⟨L,hL,hI⟩ := cyclicStratumTransition_derivative_equiv A B (A.chart q) hS
  refine ⟨L,hL,?_⟩
  have hCenter : cyclicStratumTransition A B (A.chart q) = 0 := by
    change B.chart (A.chart.symm (A.chart q)) = 0
    rw [A.chart.left_inv hq,B.center_chart_zero]
  exact hCenter ▸ hI

#print axioms raw_actual_book_order_two_native_window_and_jet
#print axioms raw_actual_book_proper_order_overlap_jet_equivalence
