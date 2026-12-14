import CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookOrderComponentSmoothPairing

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

-- Expose the very same stock operator norm on nested bilinear CLMs.
local instance rawBookPairingOperatorGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance rawBookPairingOperatorSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Actual order two and an arbitrary actual chart center in the
same component. Smoothness is of the entire operator-valued family,
not only of fixed-vector coefficient evaluations. -/
theorem raw_actual_book_order_two_component_smooth_chart (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (hΩ : CyclicNativeBilinearChartSmooth Ω)
    (p : S z 2) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
    ContDiffOn ℝ ∞ (actualBookProperOrderComponentPairingCoefficients z 2 (by decide) hAct Ω p q)
      (chartAt (K z 2 p) q).target :=
  (actualBookProperOrderComponentPairing_nativeSmooth z 2 (by decide) hAct Ω hΩ p) q

/-- At an arbitrary true coordinate, both vectors and the base
use the literal same original readout, not a center-only comparison. -/
theorem raw_actual_book_whole_component_chart_pairing_evaluated (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S z m) (q : connectedComponent p) (x u v : K z m p)
    (hx : letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
      x ∈ (chartAt (K z m p) q).target) :
    let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
    let J := cyclicStratumComponentInclusionJet A p q
    J x ∈ (A q.1).ambient.target ∧
      actualBookProperOrderComponentPairingCoefficients z m hm hAct Ω p q x u v =
        cyclicNativeBilinearInChart Ω (A q.1).ambient (J x) (J u) (J v) := by
  obtain ⟨hT,hP⟩ := actualBookProperOrderComponentPairingCoefficients_readout z m hm hAct Ω p q x hx
  exact ⟨hT,congrArg (fun B : K z m p →L[ℝ] K z m p →L[ℝ] ℝ ↦ B u v) hP⟩

#print axioms raw_actual_book_order_two_component_smooth_chart
#print axioms raw_actual_book_whole_component_chart_pairing_evaluated
