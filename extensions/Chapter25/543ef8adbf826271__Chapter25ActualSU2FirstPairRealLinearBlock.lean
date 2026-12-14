import CannasHarness.Chapter25ActualSU2FixedDiagonalCommPath

/-! The actual fixed-diagonal first-pair response and the opposite
infinitesimal conjugation motion in the literal off-diagonal plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
namespace CannasHarness.Smooth.Ch25SU2

private theorem rationalSU2ProductEntry_hasDerivAt_zero (u v : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (rationalSU2Path u t * rationalSU2Path v t).val i j)
      ((offDiagonalSkew u+offDiagonalSkew v) i j) 0 := by
  have h₀ := (rationalSU2Path_entry_hasDerivAt_zero u i 0).mul
    (rationalSU2Path_entry_hasDerivAt_zero v 0 j)
  have h₁ := (rationalSU2Path_entry_hasDerivAt_zero u i 1).mul
    (rationalSU2Path_entry_hasDerivAt_zero v 1 j)
  have h := h₀.add h₁
  have hf : (fun t : ℝ => (rationalSU2Path u t * rationalSU2Path v t).val i j) =
      ((fun t : ℝ => (rationalSU2Path u t).val i 0) *
        (fun t : ℝ => (rationalSU2Path v t).val 0 j)) +
      ((fun t : ℝ => (rationalSU2Path u t).val i 1) *
        (fun t : ℝ => (rationalSU2Path v t).val 1 j)) := by
    funext t
    change ((rationalSU2Path u t).val*(rationalSU2Path v t).val) i j = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Pi.add_apply,Pi.mul_apply]
  rw [hf]
  fin_cases i <;> fin_cases j <;>
    simpa [rationalSU2Path_zero,Matrix.add_apply,add_comm] using h

theorem fixedDiagonalFirstCommPath_entry_hasDerivAt_zero
    (z : Circle) (w : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (fixedDiagonalFirstCommPath z w t).val i j)
      (offDiagonalSkew ((fixedDiagonalPhase z-1)*w) i j) 0 := by
  have h : offDiagonalSkew (fixedDiagonalPhase z*w) + offDiagonalSkew (-w) =
      offDiagonalSkew ((fixedDiagonalPhase z-1)*w) := by
    rw [← offDiagonalSkew_add]
    congr 1
    ring
  rw [← h]
  simpa only [fixedDiagonalFirstCommPath_eq_product] using
    rationalSU2ProductEntry_hasDerivAt_zero (fixedDiagonalPhase z*w) (-w) i j

theorem rightTranslatedDiagonalMotion_entry_hasDerivAt_zero
    (z : Circle) (w : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (rightTranslatedDiagonalMotion z w t).val i j)
      (offDiagonalSkew ((1-fixedDiagonalPhase z)*w) i j) 0 := by
  have h : offDiagonalSkew w + offDiagonalSkew (-(fixedDiagonalPhase z*w)) =
      offDiagonalSkew ((1-fixedDiagonalPhase z)*w) := by
    rw [← offDiagonalSkew_add]
    congr 1
    ring
  rw [← h]
  simpa only [rightTranslatedDiagonalMotion_eq_product] using
    rationalSU2ProductEntry_hasDerivAt_zero w (-(fixedDiagonalPhase z*w)) i j

def fixedDiagonalFirstRealBlockLinear (z : Circle) (hz : z^2 ≠ 1) : ℂ ≃ₗ[ℝ] ℂ where
  toFun w := (fixedDiagonalPhase z-1)*w
  invFun w := (fixedDiagonalPhase z-1)⁻¹*w
  left_inv w := by
    change (fixedDiagonalPhase z-1)⁻¹*((fixedDiagonalPhase z-1)*w) = w
    rw [← mul_assoc,inv_mul_cancel₀ (fixedDiagonalFirstBlock_scalar_ne_zero z hz),one_mul]
  right_inv w := by
    change (fixedDiagonalPhase z-1)*((fixedDiagonalPhase z-1)⁻¹*w) = w
    rw [← mul_assoc,mul_inv_cancel₀ (fixedDiagonalFirstBlock_scalar_ne_zero z hz),one_mul]
  map_add' := mul_add _
  map_smul' r w := by
    change (fixedDiagonalPhase z-1)*((r : ℂ)*w) = (r : ℂ)*((fixedDiagonalPhase z-1)*w)
    ring

def fixedDiagonalFirstRealBlock (z : Circle) (hz : z^2 ≠ 1) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv := fixedDiagonalFirstRealBlockLinear z hz
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem fixedDiagonalFirstRealBlock_apply (z : Circle) (hz : z^2 ≠ 1) (w : ℂ) :
    fixedDiagonalFirstRealBlock z hz w = (fixedDiagonalPhase z-1)*w := rfl

theorem fixedDiagonalFirstRealBlock_inv_apply (z : Circle) (hz : z^2 ≠ 1) (w : ℂ) :
    (fixedDiagonalFirstRealBlock z hz).symm w = (fixedDiagonalPhase z-1)⁻¹*w := rfl

theorem fixedDiagonalFirstPair_actualPlane_unique_derivative
    (z : Circle) (hz : z^2 ≠ 1) (M : Matrix2)
    (hM : M 0 0 = 0 ∧ M 1 1 = 0 ∧ star M = -M) :
    ∃! w : ℂ, ∀ i j : Fin 2,
      HasDerivAt (fun t : ℝ => (fixedDiagonalFirstCommPath z w t).val i j) (M i j) 0 := by
  obtain ⟨x,hx⟩ := (offDiagonalSkew_image_iff M).mpr hM
  let e := fixedDiagonalFirstRealBlock z hz
  refine ⟨e.symm x,?_,?_⟩
  · intro i j
    have h : HasDerivAt (fun t : ℝ => (fixedDiagonalFirstCommPath z (e.symm x) t).val i j)
        (offDiagonalSkew (e (e.symm x)) i j) 0 :=
      fixedDiagonalFirstCommPath_entry_hasDerivAt_zero z (e.symm x) i j
    rwa [e.apply_symm_apply,hx] at h
  · intro w hw
    apply e.injective
    rw [e.apply_symm_apply]
    apply offDiagonalSkew_injective
    apply Matrix.ext
    intro i j
    have h : HasDerivAt (fun t : ℝ => (fixedDiagonalFirstCommPath z w t).val i j)
        (offDiagonalSkew (e w) i j) 0 :=
      fixedDiagonalFirstCommPath_entry_hasDerivAt_zero z w i j
    exact (h.unique (hw i j)).trans (congrArg (fun a : Matrix2 => a i j) hx.symm)

#print axioms fixedDiagonalFirstCommPath_entry_hasDerivAt_zero
#print axioms rightTranslatedDiagonalMotion_entry_hasDerivAt_zero
#print axioms fixedDiagonalFirstRealBlock
#print axioms fixedDiagonalFirstRealBlock_inv_apply
#print axioms fixedDiagonalFirstPair_actualPlane_unique_derivative
end CannasHarness.Smooth.Ch25SU2
