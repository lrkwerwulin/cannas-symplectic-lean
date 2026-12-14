import CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 195000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentFibers
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "V" => ActualBookUnitMoment n

/-- When the specified physical vector value has the selected height,
its actual fiber inside the literal scalar level is homeomorphic to
its fiber inside the original selected component. The maps are the
inherited subtype inclusions and the unique lift of the same points. -/
def actualBookOrderPhysicalScalarLevelMomentFiberHomeomorph
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q : connectedComponent p)
    (η : V) (hη : η (actualBookIntegralLieEmbedding n z) =
      actualBookProperOrderComponentHeight z m μ p q) :
    (actualBookOrderPhysicalScalarLevelVectorMoment z m μ p q ⁻¹' {η}) ≃ₜ
      (actualBookOrderComponentVectorMoment z m μ p ⁻¹' {η}) := by
  let H := actualBookProperOrderComponentHeight z m μ p
  let Z := actualBookIntegralLieEmbedding n z
  let L := nativeScalarHeightLevel H q
  let F := actualBookOrderComponentVectorMoment z m μ p
  let A := (F ∘ (Subtype.val : L → connectedComponent p)) ⁻¹' {η}
  let B := F ⁻¹' {η}
  change A ≃ₜ B
  have hL (r : B) : r.val ∈ L := by
    have hr : F r.val = η := Set.mem_singleton_iff.mp r.property
    exact (actualBookOrderPhysicalScalarLevel_mem_iff z m μ p q r.val).mpr
      ((congrArg (fun ξ : V => ξ Z) hr).trans hη)
  let toB : A → B := fun x => ⟨x.val.val, x.property⟩
  let liftL : B → L := fun r => ⟨r.val, hL r⟩
  let toA : B → A := fun r => ⟨liftL r, r.property⟩
  have hToB : Continuous toB :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hLiftL : Continuous liftL := continuous_subtype_val.subtype_mk _
  exact
    { toFun := toB
      invFun := toA
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl
      continuous_toFun := hToB
      continuous_invFun := hLiftL.subtype_mk _ }

/-- Off the chosen affine hyperplane the physical vector fiber of
the actual scalar level is empty; this is not a global image claim. -/
theorem actualBookOrderPhysicalScalarLevelMomentFiber_isEmpty_of_offHeight
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q : connectedComponent p)
    (η : V) (hη : η (actualBookIntegralLieEmbedding n z) ≠
      actualBookProperOrderComponentHeight z m μ p q) :
    IsEmpty (actualBookOrderPhysicalScalarLevelVectorMoment z m μ p q ⁻¹' {η}) := by
  refine ⟨fun x => hη ?_⟩
  let Z := actualBookIntegralLieEmbedding n z
  have hx : actualBookOrderPhysicalScalarLevelVectorMoment z m μ p q x.val = η :=
    Set.mem_singleton_iff.mp x.property
  exact (congrArg (fun ξ : V => ξ Z) hx).symm.trans
    ((actualBookOrderPhysicalScalarLevel_mem_iff z m μ p q x.val.val).mp x.val.property)

#print axioms actualBookOrderPhysicalScalarLevelMomentFiberHomeomorph
#print axioms actualBookOrderPhysicalScalarLevelMomentFiber_isEmpty_of_offHeight
end CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentFibers
