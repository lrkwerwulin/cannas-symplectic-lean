import CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing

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

/-- Genuine order-two case on the literal component, without
effectivity or a replacement fixed-locus manifold. -/
theorem raw_actual_book_order_two_component_pairing (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (hAlt : ∀ q v, Ω q v v = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω) (p : S z 2) (q : connectedComponent p)
    (hND : ∀ u, (∀ v, Ω ((q:S z 2):M) u v = 0) → u = 0) :
    let B := actualBookProperOrderComponentPairing z 2 (by decide) hAct Ω p q
    (∀ u, B u u=0) ∧ ∀ u, (∀ v, B u v=0) → u=0 :=
  ⟨actualBookProperOrderComponentPairing_alternating z 2 (by decide) hAct Ω hAlt p q,
    actualBookProperOrderComponentPairing_nondegenerate z 2 (by decide) hAct Ω hΩ p q hND⟩

/-- Every actual fixed vector at the second center lifts to a tangent
of the same component through original mfderiv, not a guessed frame. -/
theorem raw_actual_book_fixed_vector_has_original_component_tangent (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (v : K z m q.1) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    ∃ u : K z m p, (mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q) u = (v:E) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let J : K z m p →L[ℝ] E := mfderiv 𝓘(ℝ,K z m p) IE (cyclicStratumComponentInclusion p) q
  change ∃ u : K z m p, J u = (v:E)
  have h : LinearMap.range J.toLinearMap = K z m q.1 :=
    (actualBookProperOrderComponent_inclusion_jet z m hm hAct p q).2
  have hv : (v:E) ∈ LinearMap.range J.toLinearMap := by
    rw [h]
    exact v.property
  exact LinearMap.mem_range.mp hv

#print axioms raw_actual_book_order_two_component_pairing
#print axioms raw_actual_book_fixed_vector_has_original_component_tangent
