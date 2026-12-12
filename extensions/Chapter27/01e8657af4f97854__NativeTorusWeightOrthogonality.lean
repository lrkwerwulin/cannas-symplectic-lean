import CannasHarness.NativeTorusWeightReadout
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
open ContinuousLinearMap
namespace CannasHarness.NativeTorusWeightOrthogonality

open NativeUniformMoserNondegeneracy (Form)
open NativeTorusInfinitesimal (angleOperator angleOperator_zero infinitesimal_symplectic)
open NativeTorusWeightReadout (generator_on_weight_plane)

variable {E L G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G]
variable (ρ : G →* (E ≃L[ℝ] E)) (q : L →+ Additive G)

abbrev PhaseAction (e : ℂ →L[ℝ] E) (w : L →ₗ[ℝ] ℝ) : Prop :=
  ∀ u z, angleOperator ρ q u (e z) = e (Complex.exp ((w u : ℂ) * Complex.I) * z)

/-- Every angle period in the chosen cover evaluates to an integer multiple
of (2π) on each injectively realized old weight plane. -/
theorem period_weight_integral (e : ℂ →L[ℝ] E) (he : Function.Injective e)
    (w : L →ₗ[ℝ] ℝ) (hw : PhaseAction ρ q e w) (u : L) (hu : q u = 0) :
    ∃ n : ℤ, w u = (n : ℝ) * (2 * Real.pi) := by
  have h : angleOperator ρ q u (e 1) = e 1 := by
    unfold angleOperator
    rw [hu]
    change (ρ 1).toContinuousLinearMap (e 1) = e 1
    rw [ρ.map_one]
    rfl
  rw [hw, mul_one] at h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (he h)
  refine ⟨n, ?_⟩
  have hi := congrArg Complex.im hn
  simpa [Complex.mul_im, Complex.mul_re] using hi

variable (D : L →L[ℝ] (E →L[ℝ] E))

private theorem scalar_generator (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (e : ℂ →L[ℝ] E) (w : L →ₗ[ℝ] ℝ) (hw : PhaseAction ρ q e w) (ξ : L) (z : ℂ) :
    D ξ (e z) = w ξ • e (Complex.I * z) := by
  rw [generator_on_weight_plane ρ q D hD e w hw]
  rw [mul_assoc, ← Complex.real_smul, map_smul]

/-- Distinct weights are symplectically orthogonal when multiplication
by i on the two planes agrees with the same symplectic complex structure.
It suffices to provide its actual cross-pairing equation. -/
theorem distinct_compatible_weight_planes (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (ω : Form E) (hω : ∀ u x y, ω (angleOperator ρ q u x) (angleOperator ρ q u y) = ω x y)
    (e f : ℂ →L[ℝ] E) (w z : L →ₗ[ℝ] ℝ)
    (he : PhaseAction ρ q e w) (hf : PhaseAction ρ q f z) (hwz : w ≠ z)
    (hJ : ∀ a b, ω (e (Complex.I * a)) (f (Complex.I * b)) = ω (e a) (f b))
    (a b : ℂ) : ω (e a) (f b) = 0 := by
  obtain ⟨ξ,hξ⟩ : ∃ ξ : L, w ξ ≠ z ξ := by
    by_contra! hn
    exact hwz (LinearMap.ext hn)
  have h := infinitesimal_symplectic ρ q D hD ω hω ξ (e (Complex.I * a)) (f b)
  rw [scalar_generator ρ q D hD e w he, scalar_generator ρ q D hD f z hf] at h
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, map_smul,
    smul_apply, map_neg, neg_apply, map_smul, hJ, smul_eq_mul, smul_eq_mul] at h
  have hc : (z ξ - w ξ) * ω (e a) (f b) = 0 := by linarith
  exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hξ.symm)

end CannasHarness.NativeTorusWeightOrthogonality
