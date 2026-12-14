import CannasHarness.Chapter25ActualSU2AngularCancellationWord

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2Cancellation

private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def product (t : ℝ) : S :=
  (rationalSU2Path 1 t*rationalSU2Path Complex.I t*
    (rationalSU2Path 1 t)⁻¹*(rationalSU2Path Complex.I t)⁻¹) *
  (rationalSU2Path 1 t*rationalSU2Path (-Complex.I) t*
    (rationalSU2Path 1 t)⁻¹*(rationalSU2Path (-Complex.I) t)⁻¹)

private theorem comparison (t : ℝ) : cancellationRelator quarterPhase t = product t := by
  simp [cancellationRelator,genusThreeCommRelator,genusThreeCommutatorVariation,
    su2PairCommutator,product]

theorem literal_angular_zero_but_actual_group_word_nontrivial :
    ((1:ℂ).re*Complex.I.im-(1:ℂ).im*Complex.I.re) +
      ((1:ℂ).re*(-Complex.I).im-(1:ℂ).im*(-Complex.I).re) = 0 ∧
    (∀ t : ℝ, t ≠ 0 → product t ≠ 1) ∧
    (product 1).val 0 0 = ⟨1/2,1/2⟩ := by
  exact ⟨cancellation_literal_angular_zero,fun t ht => comparison t ▸
    cancellationRelator_ne_one quarterPhase ht,comparison 1 ▸ cancellationRelator_at_one quarterPhase⟩

theorem literal_exact_diagonal_imaginary_remainder (t : ℝ) :
    ((product t).val 0 0).im = 8*t^6 / (1+t^2)^4 := by
  rw [← comparison t,cancellationRelator_entry_exact]
  change 8*t^6*(((1+t^2)^2)⁻¹)^2 = _
  rw [inv_pow,← pow_mul,div_eq_mul_inv]

#print axioms literal_angular_zero_but_actual_group_word_nontrivial
#print axioms literal_exact_diagonal_imaginary_remainder
end CannasHarness.Independent.Ch25SU2Cancellation
