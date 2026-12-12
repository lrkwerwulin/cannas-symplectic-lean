import CannasHarness.Chapter26ActualHW20DehomogJet

/-! Exact complex rescaling covariance and radial cancellation of the
homogeneous Hermitian kernel. Only checked homogeneous providers are reused. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "IP" => inner ℂ

theorem bookSquareNorm_smul_complex (c : ℂ) (z : V) :
    bookSquareNorm (c • z) = ‖c‖^2 * bookSquareNorm z := by
  simp only [bookSquareNorm,norm_smul,mul_pow]

theorem bookComplexInner_pair_scale (c : ℂ) (u v : V) :
    IP (c • u) (c • v) = (‖c‖^2 : ℝ) * IP u v := by
  rw [inner_smul_left,inner_smul_right,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem homogeneousKernel_scale (c : ℂ) (z u v : V) (hc : c ≠ 0) (hz : z ≠ 0) :
    homogeneousKernel (c • z) (c • u) (c • v) = homogeneousKernel z u v := by
  have h1 : ((‖c‖^2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have h2 : (bookSquareNorm z : ℂ) ≠ 0 := by
    exact_mod_cast bookSquareNorm_ne hz
  unfold homogeneousKernel
  simp only [bookComplexInner_pair_scale,bookSquareNorm_smul_complex,Complex.ofReal_mul]
  field_simp [h1,h2]

theorem homogeneousKernel_radial_left (z u : V) (hz : z ≠ 0) :
    homogeneousKernel z z u = 0 := by
  have h : (bookSquareNorm z : ℂ) ≠ 0 := by
    exact_mod_cast bookSquareNorm_ne hz
  have he : IP z z = (bookSquareNorm z : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,bookSquareNorm,Complex.ofReal_pow]
    rfl
  rw [homogeneousKernel,he]
  field_simp [h]
  simp

theorem homogeneousKernel_shift_left (z u v : V) (c : ℂ) (hz : z ≠ 0) :
    homogeneousKernel z (u + c • z) v = homogeneousKernel z u v := by
  have he : homogeneousKernel z (u + c • z) v =
      homogeneousKernel z u v + conj c * homogeneousKernel z z v := by
    simp only [homogeneousKernel,inner_add_left,inner_smul_left]
    ring
  rw [he,homogeneousKernel_radial_left z v hz,mul_zero,add_zero]

theorem homogeneousKernel_shift_right (z u v : V) (c : ℂ) (hz : z ≠ 0) :
    homogeneousKernel z u (v + c • z) = homogeneousKernel z u v := by
  rw [← homogeneousKernel_conj z (v + c • z) u,homogeneousKernel_shift_left z v u c hz,
    homogeneousKernel_conj]

theorem pivot_ne_zero_ambient {n : ℕ} (i : Fin (n+1))
    (z : EuclideanSpace ℂ (Fin (n+1))) (hi : z i ≠ 0) : z ≠ 0 := by
  intro h
  subst z
  exact hi rfl

theorem homogeneousKernel_normalized_jet {n : ℕ} (i : Fin (n+1))
    (z u v : EuclideanSpace ℂ (Fin (n+1))) (hi : z i ≠ 0) :
    homogeneousKernel (bookPivotNormalize i z) (bookPivotNormalizeD i z u)
      (bookPivotNormalizeD i z v) = homogeneousKernel z u v := by
  have hz := pivot_ne_zero_ambient i z hi
  rw [bookPivotNormalize,bookPivotNormalizeD_apply i z u,bookPivotNormalizeD_apply i z v,
    homogeneousKernel_scale _ _ _ _ (inv_ne_zero hi) hz]
  simp only [sub_eq_add_neg,← neg_smul,
    homogeneousKernel_shift_left _ _ _ _ hz,homogeneousKernel_shift_right _ _ _ _ hz]

#print axioms bookComplexInner_pair_scale
#print axioms homogeneousKernel_scale
#print axioms homogeneousKernel_radial_left
#print axioms homogeneousKernel_shift_left
#print axioms homogeneousKernel_shift_right
#print axioms homogeneousKernel_normalized_jet
end CannasHarness.Smooth.Ch26HW20Hopf
