import CannasHarness.NativeCommonWeightLines
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open ContinuousLinearMap

namespace CannasHarness.NativeIntegratedWeightLines
open NativeTorusInfinitesimal (angleOperator angleOperator_zero angleOperator_add_apply)
open NativeCommonWeightLines (actual_common_eigenline_weight)

variable {E L G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

variable (ρ : G →* (E ≃L[ℝ] E)) (q : L →+ Additive G)
  (D : L →L[ℝ] (E →L[ℝ] E))

omit [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Translate the actual derivative at zero using the group law in the operator norm. -/
theorem angle_line_derivative (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (ξ : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ angleOperator ρ q (s • ξ))
      ((angleOperator ρ q (t • ξ)).comp (D ξ)) t := by
  let R := angleOperator ρ q
  have hs : HasDerivAt (fun s : ℝ ↦ (s - t) • ξ) ξ t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const ξ
  have h0 : HasFDerivAt R D ((t - t) • ξ) := by simpa using hD
  have h := h0.comp_hasDerivAt t hs
  have hc := ((compL ℝ E E E (R (t • ξ))).hasFDerivAt).comp_hasDerivAt t h
  have he : (fun s : ℝ ↦ R (t • ξ) |>.comp (R ((s - t) • ξ))) =
      fun s : ℝ ↦ R (s • ξ) := by
    funext s
    apply ContinuousLinearMap.ext
    intro x
    change R (t • ξ) (R ((s - t) • ξ) x) = R (s • ξ) x
    rw [← angleOperator_add_apply, ← add_smul, add_sub_cancel]
  change HasDerivAt (fun s : ℝ ↦ (R (t • ξ)).comp (R ((s - t) • ξ)))
    ((R (t • ξ)).comp (D ξ)) t at hc
  rw [he] at hc
  exact hc

/-- Integrate an actual eigenvalue of the derivative. The original action is
only assumed real-linear; complex-linearity is needed only for the given
realization of this derivative. -/
theorem angle_on_eigenvector (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (ξ : L) (T : E →L[ℂ] E) (hT : ∀ x, T x = D ξ x)
    (v : E) (μ : ℂ) (hv : T v = μ • v) :
    angleOperator ρ q ξ v = Complex.exp μ • v := by
  let R := angleOperator ρ q
  let a := fun t : ℝ ↦ Complex.exp (-(t : ℂ) * μ)
  let g := fun t : ℝ ↦ R (t • ξ) (a t • v)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
      exact Complex.ofRealCLM.hasDerivAt
    have ha : HasDerivAt a (a t * (-μ)) t := by
      have h := (hreal.neg.mul_const μ).cexp
      simpa [a, neg_mul] using h
    have hb := ha.smul_const v
    have hh := (angle_line_derivative ρ q D hD ξ t).clm_apply hb
    change HasDerivAt g
      (R (t • ξ) (D ξ (a t • v)) + R (t • ξ) ((a t * (-μ)) • v)) t at hh
    have hh0 : D ξ (a t • v) + (a t * (-μ)) • v = 0 := by
      rw [← hT, map_smul, hv, smul_smul, mul_neg, neg_smul, add_neg_cancel]
    rwa [← map_add, hh0, map_zero] at hh
  have hv0 : g (-1) = v := by
    have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) (-1) 0
    simpa [g, a, R, angleOperator_zero] using h
  have h := congrArg (fun x => R ξ x) hv0
  change R ξ (R ((-1 : ℝ) • ξ) (a (-1) • v)) = R ξ v at h
  rw [← angleOperator_add_apply] at h
  simpa [a, R, angleOperator_zero] using h.symm

/-- The native common infinitesimal eigenspace realizes the original
angle action on its entire complex line, with one real-linear weight. -/
theorem actual_common_line_character (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (T : L → E →L[ℂ] E) (hT : ∀ ξ x, T ξ x = D ξ x)
    (hskew : ∀ ξ x y, inner ℂ (T ξ x) y + inner ℂ x (T ξ y) = 0)
    (v : E) (hv : v ≠ 0) (μ : L → ℂ) (hμ : ∀ ξ, T ξ v = μ ξ • v) :
    ∃ w : L →ₗ[ℝ] ℝ, ∀ ξ (z : ℂ), angleOperator ρ q ξ (z • v) =
      Complex.exp ((w ξ : ℂ) * Complex.I) • (z • v) := by
  obtain ⟨w, hw⟩ := actual_common_eigenline_weight D T hT hskew v hv μ hμ
  refine ⟨w, fun ξ z => angle_on_eigenvector ρ q D hD ξ (T ξ) (hT ξ)
    (z • v) ((w ξ : ℂ) * Complex.I) ?_⟩
  rw [map_smul, hT, hw, smul_comm]

end CannasHarness.NativeIntegratedWeightLines
