import CannasHarness.Chapter21ActualHW16HermitianOrbitVelocityForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Operator
open CannasHarness.Smooth.Ch21HW16

namespace CannasHarness.Audit.HW16_3
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
local notation "K" => skewAdjoint M
attribute [local instance] hw16MatrixContinuousStar

private theorem rawMembership (ξ : H) (A : U) :
    A ∈ hw16HermitianStabilizer ξ ↔ (A:M)*(ξ:M)*(A:M)⁻¹ = (ξ:M) := by
  rw [← hw16UnitaryConjugate_eq_inverse]
  change (hw16HermitianUnitaryAction (ι := Fin n)).smul A ξ = ξ ↔ _
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact h

/-- The identity velocity criterion for the actual inverse-conjugation
stabilizer, with no preselected ambient derivative. -/
theorem rawPrintedStabilizerLieAlgebra (ξ : H) (X : M) :
    (∃ A : ℝ → U, A 0 = 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => (A t : M)) ∧
      (∀ t : ℝ, (A t:M)*(ξ:M)*(A t:M)⁻¹ = (ξ:M)) ∧
      HasDerivAt (fun t : ℝ => (A t : M)) X 0) ↔ Xᴴ = -X ∧ X*(ξ:M) = (ξ:M)*X := by
  constructor
  · rintro ⟨A,h0,hS,hF,hA⟩
    let B : ℝ → hw16HermitianStabilizer ξ := fun t => ⟨A t,(rawMembership ξ (A t)).2 (hF t)⟩
    obtain ⟨hX,hc⟩ := (homework16_3_actual_stabilizer_identity_velocities ξ X).1
      ⟨B,Subtype.ext h0,hS,hA⟩
    exact ⟨hX,sub_eq_zero.mp hc⟩
  · intro h
    rcases (homework16_3_actual_stabilizer_identity_velocities ξ X).2 ⟨h.1,sub_eq_zero.mpr h.2⟩ with ⟨A,h0,hS,hA⟩
    exact ⟨fun t => (A t : U),congrArg Subtype.val h0,hS,
      fun t => (rawMembership ξ (A t)).1 (A t).property,hA⟩

/-- This is exactly the range of velocities of real curves lifted to actual
unitary matrices, not a claim about all curves in an embedded orbit. -/
theorem rawLiftableOrbitVelocity (ξ v : H) :
    v ∈ hw16LiftableOrbitVelocities ξ ↔ ∃ A : ℝ → U, A 0 = 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => (A t : M)) ∧
      HasDerivAt (fun t : ℝ => (hw16HermitianUnitaryAction (ι := Fin n)).smul (A t) ξ) v 0 :=
  hw16Mem_liftableOrbitVelocities_iff ξ v

theorem rawPrintedTraceFormOnLiftableVelocities (ξ : H) :
    ∃! B : LinearMap.BilinForm ℝ (hw16LiftableOrbitVelocities ξ),
       B.IsAlt ∧ B.Nondegenerate ∧
       ∀ X Y : K, B (hw16VelocityToRange ξ X) (hw16VelocityToRange ξ Y) =
          (Complex.I * Matrix.trace (((X:M)*(Y:M)-(Y:M)*(X:M))*(ξ:M))).re := by
  refine ⟨hw16OrbitVelocityForm ξ,⟨hw16OrbitVelocityForm_alternating ξ,
    hw16OrbitVelocityForm_nondegenerate ξ,fun X Y => ?_⟩,?_⟩
  · simpa only [hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral] using hw16OrbitVelocityForm_pullback ξ X Y
  · intro B h
    apply hw16OrbitVelocityForm_unique ξ B
    intro X Y
    simpa only [hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral] using h.2.2 X Y

#print axioms rawPrintedStabilizerLieAlgebra
#print axioms rawLiftableOrbitVelocity
#print axioms rawPrintedTraceFormOnLiftableVelocities
end CannasHarness.Audit.HW16_3
