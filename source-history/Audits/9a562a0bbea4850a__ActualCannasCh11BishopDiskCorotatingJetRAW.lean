import CannasHarness.Chapter11ActualBishopDiskCorotatingJet

/-! Independent literal checks of the derived multiplier, the signed
real product rule, and the criterion on the original physical map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open scoped ComplexConjugate
open CannasHarness.Ch11ActualBishopDiskCorotation
namespace ActualCannasCh11BishopDiskCorotatingJetRAW

theorem raw_actual_disk_derivative_on_a_literal_real_direction (rho : ℝ)
    {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z) (v : ℂ) :
    fderiv ℝ (fun x => 1 + conj x * ((rho⁻¹ : ℝ) • G x - x)) z v =
      conj z * ((rho⁻¹ : ℝ) • fderiv ℝ G z v - v) +
        conj v * ((rho⁻¹ : ℝ) • G z - z) :=
  actual_bishop_disk_corotating_real_fderiv_apply rho hG v

theorem raw_actual_round_physical_disk_has_constant_multiplier {rho : ℝ} (hrho : 0 < rho) :
    actualBishopDiskCorotatingExtension rho (fun z => rho • z) = (fun _ => 1) := by
  funext z
  simp only [actualBishopDiskCorotatingExtension, actualBishopNormalizedDiskError, smul_smul,
    inv_mul_cancel₀ hrho.ne', one_smul, sub_self, mul_zero, add_zero]

theorem raw_actual_physical_budget_supplies_exact_trace_and_operator_control {rho : ℝ}
    (hR : 0 < rho) (G : ℂ → ℂ)
    (hG : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℝ G x)
    (hNear : ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ‖G x - rho • x‖ + ‖fderiv ℝ G x - rho • ContinuousLinearMap.id ℝ ℂ‖ ≤ rho / 4) :
    ∃ C : ℂ → ℂ, C 0 = 1 ∧
      (∀ u : ↥(Metric.sphere (0 : ℂ) 1),
        C (u:ℂ) = (rho:ℂ)⁻¹ * conj (u:ℂ) * G (u:ℂ)) ∧
      ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
        DifferentiableAt ℝ C x ∧ ‖fderiv ℝ C x‖ ≤ (1:ℝ)/4 := by
  obtain ⟨h0,hTrace,hDer⟩ := actual_bishop_physical_disk_C1_supplies_corotating_extension hR G hG hNear
  exact ⟨actualBishopDiskCorotatingExtension rho G,h0,
    fun u => hTrace u (mem_sphere_zero_iff_norm.mp u.property),hDer⟩

#print axioms raw_actual_disk_derivative_on_a_literal_real_direction
#print axioms raw_actual_round_physical_disk_has_constant_multiplier
#print axioms raw_actual_physical_budget_supplies_exact_trace_and_operator_control
end ActualCannasCh11BishopDiskCorotatingJetRAW
