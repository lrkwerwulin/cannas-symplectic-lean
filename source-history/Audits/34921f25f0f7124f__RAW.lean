import CannasHarness.Chapter21ActualHW16HermitianOrbitCoordinateOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open CannasHarness.Smooth.Ch21HW16

namespace CannasHarness.Audit.HW16_3_Closed
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
local notation "K" => skewAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

private theorem rawIsConjugate (ξ y : H) :
    y ∈ MulAction.orbit U ξ ↔ ∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹ := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨A,?_⟩
    rw [← hw16UnitaryConjugate_eq_inverse]
    exact congrArg Subtype.val h.symm
  · rintro ⟨A,h⟩
    refine ⟨A,Subtype.ext ?_⟩
    change hw16UnitaryConjugate A ξ = (y:M)
    rw [hw16UnitaryConjugate_eq_inverse,←h]

theorem rawActualMinusITracePrimitive (ξ : H) (A : H → U) (y v : H) :
    hw16TraceLiftPotential ξ (fun z => (A z:M)) y ![v] =
      -(Complex.I * Matrix.trace ((ξ:M)*((A y:M)⁻¹*fderiv ℝ (fun z => (A z:M)) y v))).re := by
  rw [hw16TraceLiftPotential_apply,Matrix.star_eq_conjTranspose,←hw16Unitary_conjTranspose_eq_inverse]
  rfl

theorem rawPrintedPositiveIOrbitFormula (ξ η : H) (P : Hw16OrbitClosedFormPatch ξ η)
    (y : H) (hy : y ∈ P.slice.chart.target)
    (hOy : ∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹) (X Y : K) :
    extDeriv (hw16TraceLiftPotential ξ (fun z => (P.lift z:M))) y
      ![hw16HermitianVelocityLinear y X,hw16HermitianVelocityLinear y Y] =
        (Complex.I * Matrix.trace (((X:M)*(Y:M)-(Y:M)*(X:M))*(y:M))).re := by
  have h := P.local_twoForm_eq y hy ((rawIsConjugate ξ y).2 hOy)
    (hw16VelocityToRange y X) (hw16VelocityToRange y Y)
  rw [hw16OrbitVelocityForm_pullback,hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral] at h
  exact h

theorem rawLiteralCompactConjugacyClass_hasClosedNondegenerateCoordinates (ξ : H) :
    IsCompact {y : H | ∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹} ∧
    ∀ η : H, (∃ A : U, (η:M) = (A:M)*(ξ:M)*(A:M)⁻¹) →
    ∃ P : Hw16OrbitClosedFormPatch ξ η,
      (0 : hw16LiftableOrbitVelocities η) ∈ P.coordinateDomain ∧ IsOpen P.coordinateDomain ∧
      ContDiffOn ℝ ∞ P.coordinateTwoForm P.coordinateDomain ∧
      (∀ x ∈ P.coordinateDomain, extDeriv P.coordinateTwoForm x = 0) ∧
      (∀ x ∈ P.coordinateDomain, ∀ v : hw16LiftableOrbitVelocities η,
        (∀ w, P.coordinateTwoForm x ![v,w] = 0) → v = 0) ∧
      (∀ x ∈ P.coordinateDomain,
        (P.coordinateMap x:M) =
          (P.coordinateLift x:M)*(ξ:M)*(P.coordinateLift x:M)⁻¹) := by
  constructor
  · have h : {y : H | ∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹} = MulAction.orbit U ξ :=
      Set.ext fun y => (rawIsConjugate ξ y).symm
    rw [h]
    exact hw16ActualHermitianOrbit_compact ξ
  · intro η hη
    obtain ⟨P⟩ := homework16_3_actual_orbit_locally_exact ξ η ((rawIsConjugate ξ η).2 hη)
    refine ⟨P,P.coordinateDomain_zero,P.coordinateDomain_open,P.coordinateTwoForm_smooth,
      P.coordinateTwoForm_closed,P.coordinateTwoForm_nondegenerate,?_⟩
    intro x hx
    have h := P.lift_represents (P.coordinateMap x) (P.coordinateMap_mem_target x hx)
      (P.coordinateMap_mem_orbit x hx)
    rw [← hw16UnitaryConjugate_eq_inverse]
    exact congrArg Subtype.val h.symm

theorem rawActualChartsAgree (ξ η ζ : H)
    (P : Hw16OrbitClosedFormPatch ξ η) (Q : Hw16OrbitClosedFormPatch ξ ζ)
    (x : hw16LiftableOrbitVelocities η) (hx : x ∈ P.coordinateDomain)
    (hQ : P.coordinateMap x ∈ Q.slice.chart.target) (v w : hw16LiftableOrbitVelocities η) :
    Q.coordinateTwoForm (Q.coordinateInverse (P.coordinateMap x))
      ![fderiv ℝ (Q.coordinateInverse ∘ P.coordinateMap) x v,
        fderiv ℝ (Q.coordinateInverse ∘ P.coordinateMap) x w] =
      P.coordinateTwoForm x ![v,w] :=
  P.coordinateTransition_preserves_twoForm Q x hx hQ v w

#print axioms rawActualMinusITracePrimitive
#print axioms rawPrintedPositiveIOrbitFormula
#print axioms rawLiteralCompactConjugacyClass_hasClosedNondegenerateCoordinates
#print axioms rawActualChartsAgree
end CannasHarness.Audit.HW16_3_Closed
