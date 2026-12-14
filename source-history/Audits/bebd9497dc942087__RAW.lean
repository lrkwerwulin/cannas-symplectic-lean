import CannasHarness.Chapter25ActualSU2FirstPairRadialResponse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2Radial

private def rawWord (z : Circle) (w : ℂ) :
    ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  stockCircleTorus z*rationalSU2Path w 1*(stockCircleTorus z)⁻¹*(rationalSU2Path w 1)⁻¹

theorem literal_native_response_open_disk_homeomorph (z : Circle) (hz : z^2 ≠ 1) :
    let mu := (z : ℂ)^2-1
    ∃ h : {w : ℂ // ‖w‖ < 1} ≃ₜ {q : ℂ // ‖q‖ < ‖mu‖/2},
      (∀ w, (h w).val = (rawWord z w.val).val 0 1) ∧
      (∀ s, (h.symm s).val =
        let q := mu⁻¹*s.val
        (2/(1+Real.sqrt (1-4*Complex.normSq q)) : ℝ) • q) := by
  dsimp only
  let h₁ : {w : ℂ // ‖w‖ < 1} ≃ₜ ↥radialUnitDisk :=
    (Homeomorph.refl ℂ).subtype fun w => (radialUnitDisk_norm w).symm
  let h₂ : ↥(nativeFirstPairTargetDisk z) ≃ₜ {q : ℂ // ‖q‖ < ‖(z : ℂ)^2-1‖/2} :=
    (Homeomorph.refl ℂ).subtype (nativeFirstPairTargetDisk_norm z)
  refine ⟨h₁.trans ((nativeFirstPairRadialHomeomorph z hz).trans h₂),?_,?_⟩
  · intro w
    exact nativeFirstPairRadialHomeomorph_apply z hz (h₁ w)
  · intro s
    exact nativeFirstPairRadialHomeomorph_inv_apply z hz (h₂.symm s)

theorem literal_native_response_exact_target_and_uniqueness (z : Circle) (hz : z^2 ≠ 1)
    (s : ℂ) :
    ‖s‖ < ‖(z : ℂ)^2-1‖/2 ↔
      ∃! w : ℂ, ‖w‖ < 1 ∧ (rawWord z w).val 0 1 = s :=
  nativeFirstPairRadialResponse_target_iff_existsUnique z hz s

#print axioms literal_native_response_open_disk_homeomorph
#print axioms literal_native_response_exact_target_and_uniqueness
end CannasHarness.Independent.Ch25SU2Radial
