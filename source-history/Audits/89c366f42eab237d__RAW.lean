import CannasHarness.Chapter21ActualHW16HermitianOrbitSlice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open CannasHarness.Smooth.Ch21HW16

namespace CannasHarness.Audit.HW16_3_Embedded
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

private theorem rawOrbitMember (ξ y : H) :
    y ∈ MulAction.orbit U ξ ↔ ∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹ := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    rw [← hw16UnitaryConjugate_eq_inverse]
    exact congrArg Subtype.val hA.symm
  · rintro ⟨A,hA⟩
    refine ⟨A,Subtype.ext ?_⟩
    change hw16UnitaryConjugate A ξ = (y:M)
    rw [hw16UnitaryConjugate_eq_inverse,← hA]

/-- A literal matrix-conjugacy class, at each actual member, is straightened
to the zero-section in an ambient smooth chart and has an actual smooth
local unitary representative. -/
theorem rawFiniteHermitianClass_ambientStraightening (ξ z : H)
    (hz : ∃ A : U, (z:M) = (A:M)*(ξ:M)*(A:M)⁻¹) :
    ∃ P : Submodule ℝ H,
    ∃ e : OpenPartialHomeomorph (hw16LiftableOrbitVelocities z × P) H,
    ∃ lift : H → U,
      z ∈ e.target ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (fun y => (lift y : M)) e.target ∧
      (∀ y ∈ e.target, (∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹) ↔ (e.symm y).2 = 0) ∧
      (∀ y ∈ e.target, (∃ A : U, (y:M) = (A:M)*(ξ:M)*(A:M)⁻¹) →
        (y:M) = (lift y:M)*(ξ:M)*(lift y:M)⁻¹) := by
  obtain ⟨S,L,hl,ho,he⟩ := hw16ActualHermitianOrbit_slice_at_member ξ z ((rawOrbitMember ξ z).2 hz)
  refine ⟨S.normal,S.chart,L,S.base_mem,S.chart_smooth,S.chart_inv_smooth,hl,?_,?_⟩
  · intro y hy
    exact (rawOrbitMember ξ y).symm.trans (ho y hy)
  · intro y hy hOy
    rw [← hw16UnitaryConjugate_eq_inverse]
    exact congrArg Subtype.val (he y hy ((rawOrbitMember ξ y).2 hOy)).symm

theorem rawActualMatrixOrbit_allTangentVelocities (ξ v : H) :
    v ∈ hw16LiftableOrbitVelocities ξ ↔
      ∃ c : ℝ → H, c 0 = ξ ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t : ℝ in 𝓝 (0:ℝ), ∃ A : U, (c t:M) = (A:M)*(ξ:M)*(A:M)⁻¹ := by
  rw [hw16ActualHermitianOrbit_tangent_velocity_iff]
  constructor
  · rintro ⟨c,h0,hd,hh⟩
    exact ⟨c,h0,hd,hh.mono fun t ht => (rawOrbitMember ξ (c t)).1 ht⟩
  · rintro ⟨c,h0,hd,hh⟩
    exact ⟨c,h0,hd,hh.mono fun t ht => (rawOrbitMember ξ (c t)).2 ht⟩

#print axioms rawFiniteHermitianClass_ambientStraightening
#print axioms rawActualMatrixOrbit_allTangentVelocities
end CannasHarness.Audit.HW16_3_Embedded
