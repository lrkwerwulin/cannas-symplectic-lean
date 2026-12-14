import CannasHarness.Chapter17ActualKodairaThurstonDeckGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Module.Equiv.Basic

/-! Exact abelianization of the actual printed deck subgroup. No
topological identification of the quotient's homology is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

noncomputable section
open Set Function
open scoped commutatorElement

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev Triple := ℤ × ℤ × ℤ
abbrev MultiplicativeTriple := Multiplicative Triple

private def coordinateReadout : Coordinates →* MultiplicativeTriple where
  toFun g := Multiplicative.ofAdd (g.a,g.c,g.d)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The retained integer translations of x₁, y₂, y₁, on the actual
generated subgroup of real permutations. -/
def deckReadout : PrintedGamma →* MultiplicativeTriple :=
  coordinateReadout.comp printedGammaCoordinates.symm.toMonoidHom

private theorem coordinateReadout_eq_one_iff (g : Coordinates) :
    coordinateReadout g = 1 ↔ g.a=0 ∧ g.c=0 ∧ g.d=0 := by
  change ((g.a,g.c,g.d) : Triple) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq]

/-- Every point of the kernel is a genuine single commutator of
members of the original group, not just in its abstract normal closure. -/
theorem deckReadout_kernel_point_is_commutator (γ : PrintedGamma) (hγ : γ ∈ deckReadout.ker) :
    ∃ δ κ : PrintedGamma, γ = ⁅δ,κ⁆ := by
  let g := printedGammaCoordinates.symm γ
  have h0 : coordinateReadout g = 1 := MonoidHom.mem_ker.mp hγ
  obtain ⟨ha,hc,hd⟩ := (coordinateReadout_eq_one_iff g).mp h0
  let d : Coordinates := ⟨0,0,0,g.b⟩
  let c : Coordinates := ⟨0,0,1,0⟩
  have hg : g = ⁅d,c⁆ := by
    rw [coordinates_commutator]
    exact Coordinates.ext ha (by simp [d,c]) hc hd
  refine ⟨printedGammaCoordinates d,printedGammaCoordinates c,?_⟩
  calc
    γ = printedGammaCoordinates g := (printedGammaCoordinates.apply_symm_apply γ).symm
    _ = printedGammaCoordinates ⁅d,c⁆ := congrArg printedGammaCoordinates hg
    _ = _ := map_commutatorElement printedGammaCoordinates d c

theorem actual_printedGamma_kernel_eq_commutator :
    deckReadout.ker = commutator PrintedGamma := by
  apply le_antisymm
  · intro γ hγ
    obtain ⟨δ,κ,h⟩ := deckReadout_kernel_point_is_commutator γ hγ
    rw [h, commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet δ κ)
  · exact Abelianization.commutator_subset_ker deckReadout

private def canonicalReadoutRepresentative (z : MultiplicativeTriple) : PrintedGamma :=
  printedGammaCoordinates ⟨z.toAdd.1,0,z.toAdd.2.1,z.toAdd.2.2⟩

private theorem canonicalReadoutRepresentative_rightInverse :
    RightInverse canonicalReadoutRepresentative deckReadout := by
  intro z
  change coordinateReadout
    (printedGammaCoordinates.symm (printedGammaCoordinates ⟨z.toAdd.1,0,z.toAdd.2.1,z.toAdd.2.2⟩)) = z
  rw [printedGammaCoordinates.symm_apply_apply]
  change Multiplicative.ofAdd ((z.toAdd.1,z.toAdd.2.1,z.toAdd.2.2) : Triple) = z
  rfl

theorem actual_printedGamma_readout_surjective : Surjective deckReadout :=
  canonicalReadoutRepresentative_rightInverse.surjective

/-- The literal group Γ/[Γ,Γ] is the free rank-three integer group. -/
def actual_printedGamma_abelianization : Abelianization PrintedGamma ≃* MultiplicativeTriple := by
  change (PrintedGamma ⧸ commutator PrintedGamma) ≃* MultiplicativeTriple
  exact (QuotientGroup.quotientMulEquivOfEq actual_printedGamma_kernel_eq_commutator.symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse deckReadout canonicalReadoutRepresentative
      canonicalReadoutRepresentative_rightInverse)

theorem actual_printedGamma_abelianization_apply (γ : PrintedGamma) :
    actual_printedGamma_abelianization (Abelianization.of γ) = deckReadout γ := by
  change QuotientGroup.kerLift deckReadout
    ((QuotientGroup.quotientMulEquivOfEq actual_printedGamma_kernel_eq_commutator.symm)
      (QuotientGroup.mk γ)) = deckReadout γ
  rw [QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.kerLift_mk]

def printedGammaAbelianizationAddEquiv : Additive (Abelianization PrintedGamma) ≃+ Triple where
  toFun x := (actual_printedGamma_abelianization x.toMul).toAdd
  invFun y := Additive.ofMul (actual_printedGamma_abelianization.symm (Multiplicative.ofAdd y))
  left_inv x := actual_printedGamma_abelianization.symm_apply_apply x.toMul
  right_inv y := actual_printedGamma_abelianization.apply_symm_apply (Multiplicative.ofAdd y)
  map_add' x y := actual_printedGamma_abelianization.map_mul x.toMul y.toMul

theorem actual_printedGamma_abelianization_rank_three :
    Module.finrank ℤ (Additive (Abelianization PrintedGamma)) = 3 := by
  let e : Additive (Abelianization PrintedGamma) ≃ₗ[ℤ] Triple :=
    printedGammaAbelianizationAddEquiv.toIntLinearEquiv
  refine e.finrank_eq.trans ?_
  change Module.finrank ℤ (ℤ × (ℤ × ℤ)) = 3
  rw [Module.finrank_prod,Module.finrank_prod]
  norm_num [CommSemiring.finrank_self]

#print axioms deckReadout_kernel_point_is_commutator
#print axioms actual_printedGamma_kernel_eq_commutator
#print axioms actual_printedGamma_readout_surjective
#print axioms actual_printedGamma_abelianization
#print axioms actual_printedGamma_abelianization_apply
#print axioms actual_printedGamma_abelianization_rank_three

end CannasHarness.Ch17ActualKodairaThurston
