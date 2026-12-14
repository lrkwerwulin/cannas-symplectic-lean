import CannasHarness.Chapter25ActualSU2FirstPairRatioInverse

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25SU2
namespace CannasHarness.Independent.Ch25SU2Ratio

private abbrev S := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
private def C (z : Circle) (w : ℂ) : S :=
  stockCircleTorus z*rationalSU2Path w 1*(stockCircleTorus z)⁻¹*(rationalSU2Path w 1)⁻¹

theorem literal_SU2_ratio_and_exact_inverse (z : Circle) (hz : z^2 ≠ 1) :
    let c := (z : ℂ)^2
    let mu := c-1
    ∃ e : {w : ℂ // ‖w‖ < 1} ≃ₜ {s : ℂ // ‖(1+c)*(mu⁻¹*s)‖ < 1},
      (∀ w, (e w).val = (C z w.val).val 0 1/(C z w.val).val 0 0) ∧
      (∀ y, (e.symm y).val =
        let q := mu⁻¹*y.val
        let r := Complex.normSq q
        let a := 1-2*r*c.re
        let x := 2*r/(a+Real.sqrt (a^2-4*r^2))
        q*(1+c*(x : ℂ))) := by
  dsimp only
  let h₁ : {w : ℂ // ‖w‖ < 1} ≃ₜ ↥radialUnitDisk :=
    (Homeomorph.refl ℂ).subtype fun w => (radialUnitDisk_norm w).symm
  let h₂ : ↥(nativeFirstPairRatioTarget z) ≃ₜ
      {s : ℂ // ‖(1+(z : ℂ)^2)*((((z : ℂ)^2)-1)⁻¹*s)‖ < 1} :=
    (Homeomorph.refl ℂ).subtype (nativeFirstPairRatioTarget_exact z)
  refine ⟨h₁.trans ((nativeFirstPairRatioHomeomorph z hz).trans h₂),?_,?_⟩
  · intro w
    exact nativeFirstPairRatioHomeomorph_apply z hz (h₁ w)
  · intro y
    exact nativeFirstPairRatioHomeomorph_inv_apply z hz (h₂.symm y)

theorem literal_SU2_ratio_eliminates_actual_product_entry (z : Circle) (hz : z^2 ≠ 1)
    (K : S) (hK : K.val 1 1 ≠ 0)
    (ht : ‖(1+(z : ℂ)^2)*((((z : ℂ)^2)-1)⁻¹*(-K.val 0 1/K.val 1 1))‖ < 1) :
    ∃! w : ℂ, ‖w‖ < 1 ∧ (C z w*K).val 0 1=0 := by
  have hp := (nativeFirstPairRatioTarget_exact z (-K.val 0 1/K.val 1 1)).mpr ht
  obtain ⟨w,⟨hw,he⟩,hu⟩ := nativeFirstPair_mul_offDiagonal_elimination z hz K hK hp
  exact ⟨w,⟨(radialUnitDisk_norm w).mp hw,he⟩,
    fun v hv => hu v ⟨(radialUnitDisk_norm v).mpr hv.1,hv.2⟩⟩

#print axioms literal_SU2_ratio_and_exact_inverse
#print axioms literal_SU2_ratio_eliminates_actual_product_entry
end CannasHarness.Independent.Ch25SU2Ratio
