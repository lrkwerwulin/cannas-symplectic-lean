import CannasHarness.Chapter14ActualComplexSpectralSplit

/-!
# The two genuine real-linear type identifications

For the actual scalar extension, the book's half-projections identify
each eigenspace with the underlying real fiber. Their inverses are exactly
twice the real tensor coefficient, and the actions of J have opposite signs.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open scoped TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

def cxFromReal (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (mu : ℂ) (hmu : mu * mu = -1) : V →ₗ[ℝ] cxType (cxExtend V J) mu :=
  ((cxTypeMap (cxExtend V J) (cx_extend_square V J hJ) mu hmu).restrictScalars ℝ).comp (realLift V)

theorem cx_from_real_plus_lifts (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxFromReal V J hJ Complex.I Complex.I_mul_I v : Cx V) =
      (1/2 : ℂ) • (realLift V v - imagLift V (J v)) := by
  change cxProject (cxExtend V J) Complex.I (realLift V v) = _
  rw [cx_project_apply, cx_extend_real_lift, cx_I_smul_real_lift]

theorem cx_from_real_minus_lifts (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I v : Cx V) =
      (1/2 : ℂ) • (realLift V v + imagLift V (J v)) := by
  change cxProject (cxExtend V J) (-Complex.I) (realLift V v) = _
  rw [cx_project_minus_I, cx_extend_real_lift, cx_I_smul_real_lift]

private theorem cx_half_real_smul (z : Cx V) : (1/2 : ℂ) • z = (1/2 : ℝ) • z := by
  have h : (algebraMap ℝ ℂ) (1/2 : ℝ) = (1/2 : ℂ) := by
    norm_num [Complex.coe_algebraMap]
  rw [← h, algebraMap_smul]

private theorem cx_from_real_plus_real_coeff (J : V →ₗ[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    realCoeff V (cxFromReal V J hJ Complex.I Complex.I_mul_I v : Cx V) = (1/2 : ℝ) • v := by
  rw [cx_from_real_plus_lifts, cx_half_real_smul, map_smul, map_sub,
    cx_real_coeff_real_lift, cx_real_coeff_imag_lift, sub_zero]

private theorem cx_from_real_minus_real_coeff (J : V →ₗ[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    realCoeff V (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I v : Cx V) = (1/2 : ℝ) • v := by
  rw [cx_from_real_minus_lifts, cx_half_real_smul, map_smul, map_add,
    cx_real_coeff_real_lift, cx_real_coeff_imag_lift, add_zero]

theorem cx_positive_imaginary_coefficient (J : V →ₗ[ℝ] V) {z : Cx V}
    (hz : z ∈ cxType (cxExtend V J) Complex.I) : imagCoeff V z = -J (realCoeff V z) := by
  have h := congrArg (realCoeff V) ((cx_type_mem_iff (cxExtend V J) _ z).mp hz)
  rw [cx_extend_real_coeff, cx_real_coeff_I_smul] at h
  rw [h, neg_neg]

theorem cx_negative_imaginary_coefficient (J : V →ₗ[ℝ] V) {z : Cx V}
    (hz : z ∈ cxType (cxExtend V J) (-Complex.I)) : imagCoeff V z = J (realCoeff V z) := by
  have h := congrArg (realCoeff V) ((cx_type_mem_iff (cxExtend V J) _ z).mp hz)
  rw [cx_extend_real_coeff, neg_smul, map_neg, cx_real_coeff_I_smul, neg_neg] at h
  exact h.symm

private theorem cx_from_real_plus_double (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxFromReal V J hJ Complex.I Complex.I_mul_I ((2:ℝ) • v) : Cx V) =
      realLift V v - imagLift V (J v) := by
  rw [cx_from_real_plus_lifts, cx_half_real_smul]
  simp only [map_smul]
  rw [← smul_sub, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul]

private theorem cx_from_real_minus_double (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I ((2:ℝ) • v) : Cx V) =
      realLift V v + imagLift V (J v) := by
  rw [cx_from_real_minus_lifts, cx_half_real_smul]
  simp only [map_smul]
  rw [← smul_add, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul]

/-- The literal kernel characterization before the normalization factor. -/
theorem cx_positive_kernel_iff (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (z : Cx V) :
    z ∈ cxType (cxExtend V J) Complex.I ↔
      ∃ v : V, z = (1:ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J v := by
  constructor
  · intro h
    refine ⟨realCoeff V z, ?_⟩
    have hr := cx_reconstruct V z
    rw [cx_positive_imaginary_coefficient V J h, map_neg, ← sub_eq_add_neg,
      cx_real_lift_apply, cx_imag_lift_apply] at hr
    exact hr.symm
  · rintro ⟨v,rfl⟩
    rw [← cx_imag_lift_apply, ← cx_real_lift_apply, ← cx_from_real_plus_double V J hJ]
    exact (cxFromReal V J hJ Complex.I Complex.I_mul_I ((2:ℝ) • v)).property

theorem cx_negative_kernel_iff (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (z : Cx V) :
    z ∈ cxType (cxExtend V J) (-Complex.I) ↔
      ∃ v : V, z = (1:ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] J v := by
  constructor
  · intro h
    refine ⟨realCoeff V z, ?_⟩
    have hr := cx_reconstruct V z
    rw [cx_negative_imaginary_coefficient V J h, cx_real_lift_apply, cx_imag_lift_apply] at hr
    exact hr.symm
  · rintro ⟨v,rfl⟩
    rw [← cx_imag_lift_apply, ← cx_real_lift_apply, ← cx_from_real_minus_double V J hJ]
    exact (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I ((2:ℝ) • v)).property

def cxRealToPositive (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) :
    V ≃ₗ[ℝ] cxType (cxExtend V J) Complex.I := by
  refine { cxFromReal V J hJ Complex.I Complex.I_mul_I with
    invFun := fun w => (2:ℝ) • realCoeff V (w : Cx V)
    left_inv := ?_
    right_inv := ?_ }
  · intro v
    change (2:ℝ) • realCoeff V (cxFromReal V J hJ Complex.I Complex.I_mul_I v : Cx V) = v
    rw [cx_from_real_plus_real_coeff, smul_smul, show (2:ℝ)*(1/2)=1 by norm_num, one_smul]
  · intro w
    apply Subtype.ext
    change (cxFromReal V J hJ Complex.I Complex.I_mul_I ((2:ℝ) • realCoeff V (w : Cx V)) : Cx V) =
      (w : Cx V)
    rw [cx_from_real_plus_double, sub_eq_add_neg, ← map_neg,
      ← cx_positive_imaginary_coefficient V J w.property, cx_reconstruct]

def cxRealToNegative (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) :
    V ≃ₗ[ℝ] cxType (cxExtend V J) (-Complex.I) := by
  refine { cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I with
    invFun := fun w => (2:ℝ) • realCoeff V (w : Cx V)
    left_inv := ?_
    right_inv := ?_ }
  · intro v
    change (2:ℝ) • realCoeff V (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I v : Cx V) = v
    rw [cx_from_real_minus_real_coeff, smul_smul, show (2:ℝ)*(1/2)=1 by norm_num, one_smul]
  · intro w
    apply Subtype.ext
    change (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I ((2:ℝ) • realCoeff V (w : Cx V)) : Cx V) =
      (w : Cx V)
    rw [cx_from_real_minus_double, ← cx_negative_imaginary_coefficient V J w.property, cx_reconstruct]

theorem cx_real_to_positive_formula (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxRealToPositive V J hJ v : Cx V) =
      (1/2 : ℂ) • ((1:ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J v) := by
  change (cxFromReal V J hJ Complex.I Complex.I_mul_I v : Cx V) = _
  rw [cx_from_real_plus_lifts, cx_real_lift_apply, cx_imag_lift_apply]

theorem cx_real_to_negative_formula (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    (cxRealToNegative V J hJ v : Cx V) =
      (1/2 : ℂ) • ((1:ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] J v) := by
  change (cxFromReal V J hJ (-Complex.I) cx_neg_I_mul_neg_I v : Cx V) = _
  rw [cx_from_real_minus_lifts, cx_real_lift_apply, cx_imag_lift_apply]

theorem cx_positive_inverse_real_coeff (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (w : cxType (cxExtend V J) Complex.I) :
    (cxRealToPositive V J hJ).symm w = (2:ℝ) • realCoeff V (w : Cx V) := rfl

theorem cx_negative_inverse_real_coeff (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (w : cxType (cxExtend V J) (-Complex.I)) :
    (cxRealToNegative V J hJ).symm w = (2:ℝ) • realCoeff V (w : Cx V) := rfl

private theorem cx_project_commutes (A : Cx V →ₗ[ℂ] Cx V) (mu : ℂ) (z : Cx V) :
    cxProject A mu (A z) = A (cxProject A mu z) := by
  rw [cx_project_apply, cx_project_apply, map_smul, map_sub, map_smul]

theorem cx_real_to_positive_J (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    cxRealToPositive V J hJ (J v) = Complex.I • cxRealToPositive V J hJ v := by
  apply Subtype.ext
  change cxProject (cxExtend V J) Complex.I (realLift V (J v)) =
    Complex.I • cxProject (cxExtend V J) Complex.I (realLift V v)
  rw [← cx_extend_real_lift, cx_project_commutes]
  exact cx_project_eigen (cxExtend V J) (cx_extend_square V J hJ)
    Complex.I Complex.I_mul_I (realLift V v)

theorem cx_real_to_negative_J (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (v : V) :
    cxRealToNegative V J hJ (J v) = (-Complex.I) • cxRealToNegative V J hJ v := by
  apply Subtype.ext
  change cxProject (cxExtend V J) (-Complex.I) (realLift V (J v)) =
    (-Complex.I) • cxProject (cxExtend V J) (-Complex.I) (realLift V v)
  rw [← cx_extend_real_lift, cx_project_commutes]
  exact cx_project_eigen (cxExtend V J) (cx_extend_square V J hJ)
    (-Complex.I) cx_neg_I_mul_neg_I (realLift V v)

theorem cx_positive_all_complex_scalars (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (c : ℂ) (v : V) :
    cxRealToPositive V J hJ (c.re • v + c.im • J v) = c • cxRealToPositive V J hJ v := by
  rw [map_add,map_smul,map_smul,cx_real_to_positive_J]
  let w := cxRealToPositive V J hJ v
  have h₁ : (c.re : ℂ) • w = c.re • w := by
    simpa only [Complex.coe_algebraMap] using algebraMap_smul ℂ c.re w
  have h₂ : (c.im : ℂ) • (Complex.I • w) = c.im • (Complex.I • w) := by
    simpa only [Complex.coe_algebraMap] using algebraMap_smul ℂ c.im (Complex.I • w)
  calc
    _ = ((c.re:ℂ) + (c.im:ℂ)*Complex.I) • w := by rw [add_smul, mul_smul, h₁, h₂]
    _ = _ := by rw [Complex.re_add_im]

theorem cx_negative_all_conjugate_scalars (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (c : ℂ) (v : V) :
    cxRealToNegative V J hJ (c.re • v + c.im • J v) = (star c) • cxRealToNegative V J hJ v := by
  rw [map_add,map_smul,map_smul,cx_real_to_negative_J]
  let w := cxRealToNegative V J hJ v
  have h₁ : (c.re : ℂ) • w = c.re • w := by
    simpa only [Complex.coe_algebraMap] using algebraMap_smul ℂ c.re w
  have h₂ : (c.im : ℂ) • ((-Complex.I) • w) = c.im • ((-Complex.I) • w) := by
    simpa only [Complex.coe_algebraMap] using algebraMap_smul ℂ c.im ((-Complex.I) • w)
  have hC : (c.re : ℂ) + (c.im : ℂ)*(-Complex.I) = star c := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc
    _ = ((c.re:ℂ) + (c.im:ℂ)*(-Complex.I)) • w := by rw [add_smul, mul_smul,h₁,h₂]
    _ = _ := by rw [hC]

#print axioms cxFromReal
#print axioms cx_positive_imaginary_coefficient
#print axioms cx_negative_imaginary_coefficient
#print axioms cx_positive_kernel_iff
#print axioms cx_negative_kernel_iff
#print axioms cxRealToPositive
#print axioms cxRealToNegative
#print axioms cx_real_to_positive_formula
#print axioms cx_real_to_negative_formula
#print axioms cx_positive_inverse_real_coeff
#print axioms cx_negative_inverse_real_coeff
#print axioms cx_real_to_positive_J
#print axioms cx_real_to_negative_J
#print axioms cx_positive_all_complex_scalars
#print axioms cx_negative_all_conjugate_scalars
end CannasHarness.Chapter14ActualComplexification
