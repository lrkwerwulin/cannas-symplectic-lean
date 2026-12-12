import CannasHarness.Chapter11ViterboActualSpectralLinkSplit

/-! Genuine orthogonal high-positive spectral directions and the
one distinguished eigenline. The mixed quadratic lower bound uses
the original symmetric compact inverse, not a model for its spectrum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 340000
noncomputable section
open Set Function Filter Module End
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLinkQuadraticBounds
open Ch11ViterboPositiveSpectralSplit Ch11ViterboPositiveSpectralComplementBound
open Ch11ViterboActualSpectralLinkSplit
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem viterbo_link_mixed_quadratic_lower
    (K : X→L[ℝ]X) (W : Submodule ℝ X)
    (hW : ∀ w∈W,K w∈W) {e : X} (he : e∈Wᗮ)
    {b ell : ℝ} (hbe : ell≤b) (hKw : ∀w∈W,b*‖w‖^2≤⟪K w,w⟫)
    (hKe : K e=ell•e) (w : W) (t : ℝ) :
    ell*‖(w:X)+t•e‖^2≤⟪K ((w:X)+t•e),(w:X)+t•e⟫ := by
  have hv : t•e∈Wᗮ := Wᗮ.smul_mem t he
  have h0 : ⟪(w:X),t•e⟫=0 := Submodule.inner_right_of_mem_orthogonal w.property hv
  have h1 : ⟪K (w:X),t•e⟫=0 := Submodule.inner_right_of_mem_orthogonal (hW _ w.property) hv
  have h2 : ⟪t•(K e),(w:X)⟫=0 := by
    rw [hKe,←mul_smul,real_inner_smul_left,real_inner_comm (w:X) e,
      Submodule.inner_right_of_mem_orthogonal w.property he,mul_zero]
  have hN : ‖(w:X)+t•e‖^2=‖(w:X)‖^2+‖t•e‖^2 := by
    simpa only [←pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (w:X) (t•e) h0
  have hQ : ⟪t•(K e),t•e⟫=ell*‖t•e‖^2 := by
    rw [hKe,smul_comm t ell e,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [hN,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,h1,h2,hQ,add_zero,zero_add]
  have hh := mul_le_mul_of_nonneg_right hbe (sq_nonneg ‖(w:X)‖)
  linarith only [hKw _ w.property,hh,show ell*(‖(w:X)‖^2+‖t•e‖^2)=ell*‖(w:X)‖^2+ell*‖t•e‖^2 from mul_add _ _ _]

theorem viterbo_native_link_unit_vector
    (K : X→L[ℝ]X) (hS : K.IsSymmetric) {ε ell d : ℝ}
    (hε : ε<ell) (hd : ell≤d) (u : X) (hu : u≠0) (hKu : K u=ell•u) :
    ∃ e : X,‖e‖=1 ∧ K e=ell•e ∧
      e∈viterboPositiveSpectralSpace K ε ∧ e∈(viterboPositiveSpectralSpace K d)ᗮ := by
  let v := (‖u‖⁻¹)•u
  have hv : ‖v‖=1 := by
    rw [show v=(‖u‖⁻¹)•u from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hK : K v=ell•v := by
    rw [show v=(‖u‖⁻¹)•u from rfl,map_smul,hKu,smul_comm]
  have huEig : HasEigenvalue K.toLinearMap ell :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hKu,hu⟩
  refine ⟨v,hv,hK,?_,viterbo_small_eigenvector_orthogonal_to_large_spectral_span K hS hd hK⟩
  exact le_iSup (fun x : ViterboPositiveEigenvalue K ε=>eigenspace K.toLinearMap x.val)
    ⟨ell,hε,huEig⟩ (mem_eigenspace_iff.mpr hK)

#print axioms viterbo_link_mixed_quadratic_lower
#print axioms viterbo_native_link_unit_vector
end CannasHarness.Smooth.Ch11ViterboActualLinkQuadraticBounds

