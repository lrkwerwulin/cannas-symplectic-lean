import CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentFibers

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 130000
noncomputable section

open Set Topology
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange
open CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentFibers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MulAction (ActualBookUnitTorus n) M]

/-- At a supplied order-two original center, the matched vector fiber
of the actual level and that of the same actual component have their
inherited topologies identified, with the center sent to itself. -/
theorem raw_actual_book_order_two_physical_vector_fiber_center
    (z : Fin n → ℤ) (μ : M → ActualBookUnitMoment n)
    (p : actualBookCircleProperOrderSet (M:=M) z 2) (q : connectedComponent p) :
    let F := actualBookOrderComponentVectorMoment z 2 μ p
    let G := actualBookOrderPhysicalScalarLevelVectorMoment z 2 μ p q
    let η := F q
    let x : nativeScalarHeightLevel (actualBookProperOrderComponentHeight z 2 μ p) q := ⟨q,rfl⟩
    let hx : x ∈ G ⁻¹' {η} := Set.mem_singleton _
    let e := actualBookOrderPhysicalScalarLevelMomentFiberHomeomorph z 2 μ p q η rfl
    (e ⟨x,hx⟩).val = q := by
  rfl

#print axioms raw_actual_book_order_two_physical_vector_fiber_center
