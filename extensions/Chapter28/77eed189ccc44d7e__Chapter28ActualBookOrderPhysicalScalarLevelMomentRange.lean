import CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
import CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 185000
noncomputable section

open Set Function
namespace CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "V" => ActualBookUnitMoment n

/-- Literal physical vector moment on the already selected original
connected component of the proper-order set. -/
def actualBookOrderComponentVectorMoment
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) : connectedComponent p → V :=
  μ ∘ cyclicStratumComponentInclusion p

/-- Restrict to the actual inherited scalar level H = H(q). No separate
quotient or moment choice is part of this definition. -/
def actualBookOrderPhysicalScalarLevelVectorMoment
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q : connectedComponent p) :
    nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q → V :=
  actualBookOrderComponentVectorMoment z m μ p ∘ Subtype.val

/-- The true original scalar level condition is exactly physical
evaluation of the selected component covector on the original Z. -/
theorem actualBookOrderPhysicalScalarLevel_mem_iff
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q r : connectedComponent p) :
    r ∈ nativeScalarHeightLevel (actualBookProperOrderComponentHeight z m μ p) q ↔
      actualBookOrderComponentVectorMoment z m μ p r (actualBookIntegralLieEmbedding n z) =
        actualBookProperOrderComponentHeight z m μ p q := Iff.rfl

/-- The actual physical vector moment image of the selected literal
level is exactly the affine cut of the selected component's image.
No moment image of all of M is substituted. -/
theorem actualBookOrderPhysicalScalarLevelVectorMoment_range
    (z : Fin n → ℤ) (m : ℕ) (μ : M → V) (p : S z m) (q : connectedComponent p) :
    Set.range (actualBookOrderPhysicalScalarLevelVectorMoment z m μ p q) =
      Set.range (actualBookOrderComponentVectorMoment z m μ p) ∩
        {η | η (actualBookIntegralLieEmbedding n z) =
          actualBookProperOrderComponentHeight z m μ p q} := by
  let H := actualBookProperOrderComponentHeight z m μ p
  let Z := actualBookIntegralLieEmbedding n z
  let L := nativeScalarHeightLevel H q
  let F := actualBookOrderComponentVectorMoment z m μ p
  change Set.range (F ∘ (Subtype.val : L → connectedComponent p)) =
    Set.range F ∩ {η | η Z = H q}
  ext η
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.val, rfl⟩,
      (actualBookOrderPhysicalScalarLevel_mem_iff z m μ p q x.val).mp x.property⟩
  · rintro ⟨⟨r, hr⟩, hη⟩
    have hL : r ∈ L := (actualBookOrderPhysicalScalarLevel_mem_iff z m μ p q r).mpr
      ((congrArg (fun ξ : V => ξ Z) hr).trans hη)
    exact ⟨⟨r, hL⟩, hr⟩

#print axioms actualBookOrderComponentVectorMoment
#print axioms actualBookOrderPhysicalScalarLevelVectorMoment
#print axioms actualBookOrderPhysicalScalarLevel_mem_iff
#print axioms actualBookOrderPhysicalScalarLevelVectorMoment_range
end CannasHarness.Chapter28ActualBookOrderPhysicalScalarLevelMomentRange
