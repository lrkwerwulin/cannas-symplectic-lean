import CannasHarness.Chapter19ActualKeplerRadialEnergy

/-! Runge–Lenz algebra for the original inverse-square Hamiltonian.
All signs and factors refer to actual momentum, not velocity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Chapter19ActualKeplerRungeLenz
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

private theorem keplerVector_ext_three {v w : Position}
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- The original cross product squared in the actual position direction. -/
theorem actual_q_cross_angularMomentum (q p : Position) :
    angularMomentum q (angularMomentum q p) = ⟪q,p⟫_ℝ • q - ‖q‖^2 • p := by
  apply keplerVector_ext_three <;>
    simp only [angularMomentum_first,angularMomentum_second,angularMomentum_third,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.inner_apply,Real.inner_apply,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] <;> ring

theorem actual_p_cross_angularMomentum (q p : Position) :
    angularMomentum p (angularMomentum q p) = ‖p‖^2 • q - ⟪q,p⟫_ℝ • p := by
  apply keplerVector_ext_three <;>
    simp only [angularMomentum_first,angularMomentum_second,angularMomentum_third,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.inner_apply,Real.inner_apply,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] <;> ring

theorem actual_p_cross_angularMomentum_inner_position (q p : Position) :
    ⟪angularMomentum p (angularMomentum q p),q⟫_ℝ = ‖angularMomentum q p‖^2 := by
  rw [actual_p_cross_angularMomentum,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,angularMomentum_norm_sq,real_inner_comm q p]
  ring

/-- For the book coefficient κ, attractive gravity means κ<0.
The plus sign adds a negative radial term in that case. -/
def actualRungeLenz (m κ : ℝ) (q p : Position) : Position :=
  angularMomentum p (angularMomentum q p) + ((m*κ)/‖q‖) • q

theorem actualRungeLenz_perpendicular_normal (m κ : ℝ) (q p : Position) :
    ⟪angularMomentum q p,actualRungeLenz m κ q p⟫_ℝ = 0 := by
  let L := angularMomentum q p
  change ⟪L,angularMomentum p L + ((m*κ)/‖q‖) • q⟫_ℝ = 0
  rw [inner_add_right,real_inner_smul_right,real_inner_comm (angularMomentum p L) L,
    angularMomentum_perpendicular_momentum p L,angularMomentum_perpendicular_position q p,
    mul_zero,add_zero]

/-- The scalar relation uses the genuine spatial position, before
any choice of a phase angle or conic axes. -/
theorem actualRungeLenz_inner_position (m κ : ℝ) {q : Position} (hq : q ≠ 0) (p : Position) :
    ⟪actualRungeLenz m κ q p,q⟫_ℝ = ‖angularMomentum q p‖^2 + m*κ*‖q‖ := by
  have hr := norm_ne_zero_iff.mpr hq
  rw [actualRungeLenz,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    actual_p_cross_angularMomentum_inner_position]
  field_simp [hr]

/-- Eccentricity is linked to the exact Hamiltonian, without an
extra bound-orbit assumption or normalization of the mass. -/
theorem actualRungeLenz_norm_sq {m : ℝ} (hm : m ≠ 0) (κ : ℝ)
    {q : Position} (hq : q ≠ 0) (p : Position) :
    ‖actualRungeLenz m κ q p‖^2 =
      (m*κ)^2 + 2*m*phaseEnergy m κ (q,p)*‖angularMomentum q p‖^2 := by
  have hr := norm_ne_zero_iff.mpr hq
  let L := angularMomentum q p
  let c := (m*κ)/‖q‖
  have hR : ‖c • q‖^2 = (m*κ)^2 := by
    rw [← real_inner_self_eq_norm_sq (c • q),real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp [c]
    field_simp [hr]
  have hP : ⟪p,L⟫_ℝ = 0 := (real_inner_comm L p).trans
    (angularMomentum_perpendicular_momentum q p)
  change ‖angularMomentum p L + c • q‖^2 =
    (m*κ)^2 + 2*m*(‖p‖^2/(2*m)+κ/‖q‖)*‖L‖^2
  rw [norm_add_sq_real,angularMomentum_norm_sq p L,hP,hR,real_inner_smul_right,
    actual_p_cross_angularMomentum_inner_position]
  dsimp [c,L]
  field_simp [hm,hr]
  ring

#print axioms actual_q_cross_angularMomentum
#print axioms actual_p_cross_angularMomentum
#print axioms actual_p_cross_angularMomentum_inner_position
#print axioms actualRungeLenz_perpendicular_normal
#print axioms actualRungeLenz_inner_position
#print axioms actualRungeLenz_norm_sq
end CannasHarness.Chapter19ActualKeplerRungeLenz
