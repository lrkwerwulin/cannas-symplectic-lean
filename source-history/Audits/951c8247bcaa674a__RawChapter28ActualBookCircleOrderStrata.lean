import CannasHarness.Chapter28ActualBookCircleDenseFree

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleOrderStrata
open CannasHarness.Chapter28ActualBookCircleDenseFree

/-- Actual reciprocal lattice arithmetic has the divisibility
orientation 2 | 6, not the false 4 | 6 direction. -/
theorem raw_book_order_six_detects_two_not_four :
    (1/2:ℝ) ∈ AddSubgroup.zmultiples (1/6:ℝ) ∧ (1/4:ℝ) ∉ AddSubgroup.zmultiples (1/6:ℝ) :=
  ⟨(reciprocal_mem_returnZmultiples_iff_dvd 2 6 (by decide) (by decide)).mpr (by decide),
    (reciprocal_mem_returnZmultiples_iff_dvd 4 6 (by decide) (by decide)).not.mpr (by decide)⟩

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- A true original proper sixth-order phase stabilizer cannot be a
limit of true fourth-order points, with no connection hypothesis. -/
theorem raw_original_fourth_order_limits_exclude_proper_sixth (z : Fin n → ℤ) (q : M)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hProper : q ∉ actualBookCircleFullFixedSet z)
    (hCard : Nat.card (actualBookUnitPhaseStabilizer z q) = 6) :
    q ∉ closure (actualBookCircleProperOrderSet z 4) := by
  intro hq
  have h := (actualBookCircleProperOrderSet_frontier_divides z 4 (by decide) hAct).2 q hq hProper
  rw [hCard] at h
  exact (by decide : ¬ (4:ℕ) ∣ 6) h

variable [CompleteSpace E] [PreconnectedSpace M] [CompactSpace M]

/-- The authentic primitive original cocharacter transfers the
provided effectiveness of the whole torus, not an assumed free stratum. -/
theorem raw_original_primitive_circle_actual_open_dense_free (z c : Fin n → ℤ) (hprim : c ⬝ᵥ z = 1)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (hEff : ∀ g : T, (∀ q : M, g • q = q) → g = 1) :
    IsOpen (actualBookCircleFreeSet (M:=M) z) ∧ Dense (actualBookCircleFreeSet (M:=M) z) :=
  actualBookCircleFreeSet_open_dense z hAct
    (actualBookCircleRestrictedEffective_of_primitive_ambient z c hprim hEff)

#print axioms raw_book_order_six_detects_two_not_four
#print axioms raw_original_fourth_order_limits_exclude_proper_sixth
#print axioms raw_original_primitive_circle_actual_open_dense_free
