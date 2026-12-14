import CannasHarness.Chapter24WeightedSupportCircle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-! Cannas §24.5, positive weights in arbitrary finite complex
dimension: the actual smooth signed moment has surjective full
real differential on every negative level. The literal level
is sent to the standard quadratic sphere by the diagonal rescaling. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
noncomputable section
open scoped Topology ContDiff BigOperators

namespace CannasHarness.Chapter24WeightedRegularEllipsoid
open Chapter24WeightedSupportCircle

variable {n : ℕ}

theorem actual_weighted_moment_contDiff (w : Fin n → ℕ) :
    ContDiff ℝ ∞ (momentValue w) := by
  have h (i : Fin n) : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ (w i : ℝ) * ‖z i‖ ^ 2) := by
    let ev : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hr : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ (z i).re) := (Complex.reCLM.comp ev).contDiff
    have hi : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ (z i).im) := (Complex.imCLM.comp ev).contDiff
    have hn : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ ‖z i‖ ^ 2) := by
      have he : (fun z : Fin n → ℂ ↦ ‖z i‖ ^ 2) =
          (fun z : Fin n → ℂ ↦ (z i).re ^ 2 + (z i).im ^ 2) := by
        funext z
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
      rw [he]
      exact (hr.pow 2).add (hi.pow 2)
    exact contDiff_const.mul hn
  have hs : ContDiff ℝ ∞ (fun z : Fin n → ℂ ↦ ∑ i, (w i : ℝ) * ‖z i‖ ^ 2) :=
    ContDiff.sum fun i _ ↦ h i
  exact contDiff_const.mul hs

private theorem weighted_moment_real_smul (w : Fin n → ℕ) (t : ℝ) (z : Fin n → ℂ) :
    momentValue w (t • z) = t ^ 2 * momentValue w z := by
  have hs : (∑ i, (w i : ℝ) * ‖(t • z) i‖ ^ 2) = ∑ i, t ^ 2 * ((w i : ℝ) * ‖z i‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  unfold momentValue
  rw [hs,← Finset.mul_sum]
  ring

theorem actual_weighted_moment_radial_fderiv (w : Fin n → ℕ) (z : Fin n → ℂ) :
    fderiv ℝ (momentValue w) z z = 2 * momentValue w z := by
  let u : ℝ →L[ℝ] (Fin n → ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hu : ∀ t : ℝ, u t = t • z := fun _ ↦ rfl
  have hu1 : u 1 = z := (hu 1).trans (one_smul ℝ z)
  have hF : HasFDerivAt (momentValue w) (fderiv ℝ (momentValue w) z) (u 1) := by
    rw [hu1]
    exact ((actual_weighted_moment_contDiff w).differentiable (by simp) z).hasFDerivAt
  have hG := (hF.comp (1 : ℝ) u.hasFDerivAt).hasDerivAt
  have hfun : (momentValue w ∘ u : ℝ → ℝ) = fun t : ℝ ↦ t^2 * momentValue w z := by
    funext t
    exact (congrArg (momentValue w) (hu t)).trans (weighted_moment_real_smul w t z)
  have hG' : HasDerivAt (fun t : ℝ ↦ t^2 * momentValue w z)
      (fderiv ℝ (momentValue w) z z) 1 := by
    change HasDerivAt (momentValue w ∘ u) (fderiv ℝ (momentValue w) z (u 1)) 1 at hG
    rw [hfun,hu1] at hG
    exact hG
  have hS : HasDerivAt (fun t : ℝ ↦ t^2 * momentValue w z) (2 * momentValue w z) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (momentValue w z)
  exact hG'.deriv.symm.trans hS.deriv

/-- The full real differential is onto, not merely the reduced
one-dimensional radial derivative, on each literal negative level. -/
theorem actual_weighted_negative_level_regular (w : Fin n → ℕ) (z : Fin n → ℂ)
    {ξ : ℝ} (hξ : ξ < 0) (hz : momentValue w z = ξ) :
    Function.Surjective (fderiv ℝ (momentValue w) z) := by
  intro t
  have hden : 2 * ξ ≠ 0 := by linarith
  refine ⟨(t / (2*ξ)) • z,?_⟩
  rw [map_smul,actual_weighted_moment_radial_fderiv,hz,smul_eq_mul,div_mul_cancel₀ _ hden]

private def diagonalHomeomorph (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0) :
    (Fin n → ℂ) ≃ₜ (Fin n → ℂ) where
  toEquiv := {
    toFun := fun z i ↦ (a i : ℂ) * z i
    invFun := fun z i ↦ (↑((a i)⁻¹) : ℂ) * z i
    left_inv := by
      intro z
      funext i
      have hi : (a i : ℂ) ≠ 0 := by exact_mod_cast ha i
      change ((↑((a i)⁻¹)) : ℂ) * ((a i : ℂ) * z i) = z i
      rw [Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ hi,one_mul]
    right_inv := by
      intro z
      funext i
      have hi : (a i : ℂ) ≠ 0 := by exact_mod_cast ha i
      change (a i : ℂ) * (((↑((a i)⁻¹)) : ℂ) * z i) = z i
      rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ hi,one_mul] }
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

/-- The actual negative level is exactly the ellipsoid carried to the
ordinary quadratic sphere of radius squared minus twice the signed
value by coordinatewise multiplication by the positive square roots
of the actual weights. The inherited topologies are unchanged. -/
def actual_weighted_level_to_quadratic_sphere (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) :
    {z : Fin n → ℂ // momentValue w z = ξ} ≃ₜ
      {y : Fin n → ℂ // (∑ i, ‖y i‖ ^ 2) = -2*ξ} := by
  let e := diagonalHomeomorph (fun i ↦ Real.sqrt (w i : ℝ))
    (fun i ↦ (Real.sqrt_pos.2 (Nat.cast_pos.mpr (hw i))).ne')
  apply e.subtype
  intro z
  have he : (∑ i, ‖e z i‖ ^ 2) = ∑ i, (w i : ℝ) * ‖z i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    change ‖(↑(Real.sqrt (w i : ℝ)) : ℂ) * z i‖ ^ 2 = (w i : ℝ) * ‖z i‖ ^ 2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  change -(1/2 : ℝ) * (∑ i, (w i : ℝ) * ‖z i‖ ^ 2) = ξ ↔
    (∑ i, ‖e z i‖ ^ 2) = -2*ξ
  rw [he]
  constructor <;> intro h <;> linarith

theorem actual_weighted_level_sphere_apply (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (ξ : ℝ) (z : {z : Fin n → ℂ // momentValue w z = ξ}) (i : Fin n) :
    (actual_weighted_level_to_quadratic_sphere w hw ξ z).val i =
      (↑(Real.sqrt (w i : ℝ)) : ℂ) * z.val i := rfl

#print axioms actual_weighted_moment_contDiff
#print axioms actual_weighted_moment_radial_fderiv
#print axioms actual_weighted_negative_level_regular
#print axioms actual_weighted_level_sphere_apply
end CannasHarness.Chapter24WeightedRegularEllipsoid
