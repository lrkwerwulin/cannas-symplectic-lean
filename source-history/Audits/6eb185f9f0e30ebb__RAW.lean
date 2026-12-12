import CannasHarness.Chapter21ActualHW16HermitianCompactOrbit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Operator
open CannasHarness.Smooth.Ch21HW16

namespace CannasHarness.Audit.HW16_3_Compact
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem rawActualMatrixConjugacyClass_compact (ξ : H) :
    IsCompact {η : H | ∃ A : U, (η:M) = (A:M)*(ξ:M)*(A:M)⁻¹} := by
  convert hw16ActualHermitianOrbit_compact ξ using 1
  ext η
  change (∃ A : U, (η:M) = (A:M)*(ξ:M)*(A:M)⁻¹) ↔ (∃ A : U, A • ξ = η)
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,Subtype.ext ?_⟩
    change hw16UnitaryConjugate A ξ = ↑η
    rw [hw16UnitaryConjugate_eq_inverse,← h]
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    rw [← hw16UnitaryConjugate_eq_inverse,← h]
    rfl

theorem rawActualMatrixConjugacyClass_nearIdentity (ξ : H) {V : Set U}
    (hV : IsOpen V) (h1 : 1 ∈ V) :
    ∃ W : Set H, IsOpen W ∧ ξ ∈ W ∧ ∀ η ∈ W,
      (∃ A : U, (η:M) = (A:M)*(ξ:M)*(A:M)⁻¹) →
      ∃ A ∈ V, (η:M) = (A:M)*(ξ:M)*(A:M)⁻¹ := by
  obtain ⟨W,hW,hξ,h⟩ := hw16ActualHermitianOrbit_representatives_near_identity ξ hV h1
  refine ⟨W,hW,hξ,?_⟩
  rintro η hη ⟨A,hA⟩
  have he : A • ξ = η := by
    apply Subtype.ext
    change hw16UnitaryConjugate A ξ = ↑η
    rw [hw16UnitaryConjugate_eq_inverse,← hA]
  obtain ⟨B,hB,hE⟩ := h (show η ∈ W ∩ MulAction.orbit U ξ from ⟨hη,A,he⟩)
  refine ⟨B,hB,?_⟩
  rw [← hw16UnitaryConjugate_eq_inverse,← hE]
  rfl

#print axioms rawActualMatrixConjugacyClass_compact
#print axioms rawActualMatrixConjugacyClass_nearIdentity
end CannasHarness.Audit.HW16_3_Compact
