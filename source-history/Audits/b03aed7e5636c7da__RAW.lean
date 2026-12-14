import CannasHarness.Chapter19ActualPotentialTiltTopology
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Literal-type consumers on a general actual open domain and a nonempty
one-dimensional example where the actual zero Hessian differs from the
actual invertible Hessian of the quadratic potential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section

open Set Filter
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch19PotentialJets

namespace CannasHarness.Audit.Ch19PotentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_unconditional_Gdelta [FiniteDimensional ℝ E] (U : Set E) (hU : IsOpen U) :
    IsGδ {p : Potential hU | ∀ x : U, firstAt p x = 0 → Function.Bijective (hessianAt p x)} :=
  actual_morse_isGdelta hU

theorem raw_tilt_limit (U : Set E) (hU : IsOpen U) (F : E → ℝ)
    (hs : ContDiffOn ℝ ∞ F U) :
    Tendsto (actualTilt hU F hs) (𝓝 (0 : E →L[ℝ] ℝ)) (𝓝 (actualPotential hU F hs)) :=
  tendsto_actualTilt_zero hU F hs

theorem raw_conditional_density (U : Set E) (hU : IsOpen U)
    (small : ∀ (F : E → ℝ), ContDiffOn ℝ ∞ F U → ∀ ε : ℝ, 0 < ε →
      ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ < ε ∧
        ∀ x ∈ U, fderiv ℝ (fun y => F y - ℓ y) x = 0 →
          Function.Bijective (fderiv ℝ (fderiv ℝ (fun y => F y - ℓ y)) x)) :
    Dense {p : Potential hU | ∀ x : U, firstAt p x = 0 → Function.Bijective (hessianAt p x)} :=
  actual_morse_dense_of_small_tilts hU small

private def W : Set ℝ := Ioo (-2 : ℝ) 2
private theorem hW : IsOpen W := isOpen_Ioo
private def q (x : ℝ) : ℝ := x * x
private theorem qSmooth : ContDiffOn ℝ ∞ q W :=
  (show ContDiff ℝ ∞ q from contDiff_id.mul contDiff_id).contDiffOn
private theorem zeroSmooth : ContDiffOn ℝ ∞ (fun _ => (0 : ℝ)) W :=
  contDiff_const.contDiffOn

private def I : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
private def A : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := I.smulRight I

private theorem qFirst (x : ℝ) : fderiv ℝ q x = x • I + x • I := by
  have h : HasFDerivAt (fun t : ℝ => t) I x := hasFDerivAt_id x
  exact (HasFDerivAt.mul h h).fderiv

private theorem qHessian (x : ℝ) : fderiv ℝ (fderiv ℝ q) x = A + A := by
  rw [show fderiv ℝ q = fun t : ℝ => t • I + t • I from funext qFirst]
  have h : HasFDerivAt (fun t : ℝ => t • I) A x := A.hasFDerivAt
  exact (h.add h).fderiv

private theorem qHessian_bijective (x : ℝ) : Function.Bijective (fderiv ℝ (fderiv ℝ q) x) := by
  rw [qHessian]
  constructor
  · intro a b hab
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hab
    change a * 1 + a * 1 = b * 1 + b * 1 at h
    simp only [mul_one, ← two_mul] at h
    exact mul_left_cancel₀ two_ne_zero h
  · intro L
    refine ⟨L 1 / 2, ?_⟩
    apply ContinuousLinearMap.ext
    intro y
    have hy : L y = y * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul y (1 : ℝ)
    change (L 1 / 2) * y + (L 1 / 2) * y = L y
    calc
      _ = ((L 1 / 2) * 2) * y := by rw [← add_mul, mul_two]
      _ = L y := by rw [div_mul_cancel₀ _ two_ne_zero, hy, mul_comm]

theorem raw_actual_quadratic_and_flat :
    Morse (actualPotential hW q qSmooth) ∧
      ¬ Morse (actualPotential hW (fun _ => (0 : ℝ)) zeroSmooth) := by
  constructor
  · exact (actualPotential_morse_iff hW _ _).mpr (fun x _ _ => qHessian_bijective x)
  · intro h
    have hx : (0 : ℝ) ∈ W := by
      change (-2 : ℝ) < 0 ∧ (0 : ℝ) < 2
      exact ⟨neg_lt_zero.mpr zero_lt_two, zero_lt_two⟩
    have hh := (actualPotential_morse_iff hW _ _).mp h 0 hx (by simp)
    have he : fderiv ℝ (fderiv ℝ (fun _ : ℝ => (0 : ℝ))) (0 : ℝ) = 0 := by simp
    rw [he] at hh
    exact one_ne_zero (hh.1 (a₁ := (1 : ℝ)) (a₂ := 0) rfl)

#print axioms raw_unconditional_Gdelta
#print axioms raw_tilt_limit
#print axioms raw_conditional_density
#print axioms raw_actual_quadratic_and_flat

end CannasHarness.Audit.Ch19PotentialJets
