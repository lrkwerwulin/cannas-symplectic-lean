import CannasHarness.Chapter25ActualSU2FirstPairRealLinearBlock

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2FirstBlock

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def X (w : ℂ) : M := !![0,w;-star w,0]
private def F (z : Circle) (w : ℂ) (t : ℝ) : S :=
  stockCircleTorus z*rationalSU2Path w t*(stockCircleTorus z)⁻¹*(rationalSU2Path w t)⁻¹
private def R (z : Circle) (w : ℂ) (t : ℝ) : S :=
  rationalSU2Path w t*stockCircleTorus z*(rationalSU2Path w t)⁻¹*(stockCircleTorus z)⁻¹

theorem literal_SU2_native_invertible_real_first_block (z : Circle) (hz : z^2 ≠ 1) :
    ∃ e : ℂ ≃L[ℝ] ℂ,
      (∀ w, e w = ((z : ℂ)^2-1)*w) ∧
      (∀ w, e.symm w = ((z : ℂ)^2-1)⁻¹*w) ∧
      (∀ (w : ℂ) (i j : Fin 2),
        HasDerivAt (fun t : ℝ => (F z w t).val i j) (X (e w) i j) 0 ∧
        HasDerivAt (fun t : ℝ => (R z w t).val i j) (X ((1-(z : ℂ)^2)*w) i j) 0) := by
  exact ⟨fixedDiagonalFirstRealBlock z hz,fixedDiagonalFirstRealBlock_apply z hz,
    fixedDiagonalFirstRealBlock_inv_apply z hz,fun w i j =>
      ⟨fixedDiagonalFirstCommPath_entry_hasDerivAt_zero z w i j,
       rightTranslatedDiagonalMotion_entry_hasDerivAt_zero z w i j⟩⟩

theorem literal_SU2_native_actual_plane_response_unique
    (z : Circle) (hz : z^2 ≠ 1) (A : M) (hA : A 0 0 = 0 ∧ A 1 1 = 0 ∧ star A = -A) :
    ∃! w : ℂ, ∀ i j : Fin 2, HasDerivAt (fun t : ℝ => (F z w t).val i j) (A i j) 0 :=
  fixedDiagonalFirstPair_actualPlane_unique_derivative z hz A hA

theorem literal_SU2_native_exact_first_offdiagonal (z : Circle) (w : ℂ) (t : ℝ) :
    (F z w t).val 0 1 = (su2CommNormalizer t w : ℂ)^2*(t : ℂ)*(((z : ℂ)^2-1)*w) :=
  fixedDiagonalFirstCommPath_offDiagonal_exact z w t

#print axioms literal_SU2_native_invertible_real_first_block
#print axioms literal_SU2_native_actual_plane_response_unique
#print axioms literal_SU2_native_exact_first_offdiagonal
end CannasHarness.Independent.Ch25SU2FirstBlock
