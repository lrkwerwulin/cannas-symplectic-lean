import CannasHarness.NativeTorusInfinitesimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped BigOperators
open ContinuousLinearMap

namespace CannasHarness.NativeTorusWeightReadout
open NativeUniformMoserNondegeneracy (Form)
open NativeTorusInfinitesimal (angleOperator)
open NativeFixedPointAngleGenerators (linear_orbit_derivative)
open NativeFixedPointMoment (quadratic)
open NativeFixedPointMomentVector (quadraticDual)

theorem phase_derivative (a : ℝ) (z : ℂ) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I) * z)
      ((a : ℂ) * Complex.I * z) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) 0
    exact Complex.ofRealCLM.hasDerivAt
  have hh := ((h.mul_const (a : ℂ)).mul_const Complex.I).cexp.mul_const z
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hh

variable {E L G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G]
variable (ρ : G →* (E ≃L[ℝ] E)) (q : L →+ Additive G)
variable (D : L →L[ℝ] (E →L[ℝ] E))

/-- Differentiate the original angle action on a supplied actual
complex weight plane. No infinitesimal action on the plane is assumed. -/
theorem generator_on_weight_plane (hD : HasFDerivAt (angleOperator ρ q) D 0)
    (plane : ℂ →L[ℝ] E) (weight : L →ₗ[ℝ] ℝ)
    (hw : ∀ u z, angleOperator ρ q u (plane z) =
      plane (Complex.exp ((weight u : ℂ) * Complex.I) * z))
    (ξ : L) (z : ℂ) :
    D ξ (plane z) = plane ((weight ξ : ℂ) * Complex.I * z) := by
  have ha := linear_orbit_derivative (angleOperator ρ q) D hD ξ (plane z)
  have hb := plane.hasFDerivAt.comp_hasDerivAt 0 (phase_derivative (weight ξ) z)
  have eq : (fun t : ℝ ↦ angleOperator ρ q (t • ξ) (plane z)) =
      fun t : ℝ ↦ plane (Complex.exp ((t : ℂ) * (weight ξ : ℂ) * Complex.I) * z) := by
    funext t
    rw [hw, map_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [eq] at ha
  exact ha.unique hb

private theorem im_generator_pair (a : ℝ) (z : ℂ) :
    (star ((a : ℂ) * Complex.I * z) * z).im = -a * Complex.normSq z := by
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- The actual quadratic dual moment has the diagonal weighted
squared-norm expression on a supplied symplectic weight family. -/
theorem quadraticDual_on_weight_family {ι : Type*} [Fintype ι]
    (hD : HasFDerivAt (angleOperator ρ q) D 0) (ω : Form E)
    (e : ι → ℂ →L[ℝ] E) (weight : ι → L →ₗ[ℝ] ℝ)
    (hw : ∀ i u z, angleOperator ρ q u (e i z) =
      e i (Complex.exp ((weight i u : ℂ) * Complex.I) * z))
    (hdiag : ∀ i v w, ω (e i v) (e i w) = (star v * w).im)
    (horth : ∀ i j, i ≠ j → ∀ v w, ω (e i v) (e j w) = 0)
    (z : ι → ℂ) (ξ : L) :
    quadraticDual ω D.toLinearMap (∑ i, e i (z i)) ξ =
      -(1/2 : ℝ) * ∑ i, weight i ξ * Complex.normSq (z i) := by
  classical
  change (1/2 : ℝ) * ω (D ξ (∑ i, e i (z i))) (∑ i, e i (z i)) = _
  let v : E := ∑ i, e i (z i)
  let f : E →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp (ω.comp (D ξ))
  have hfinite : ω (D ξ v) v = ∑ i, ω (D ξ (e i (z i))) v := by
    exact map_sum f (fun i => e i (z i)) Finset.univ
  change (1/2 : ℝ) * ω (D ξ v) v = _
  rw [hfinite]
  have hsum (i : ι) :
      ω (D ξ (e i (z i))) (∑ j, e j (z j)) =
        -(weight i ξ * Complex.normSq (z i)) := by
    rw [generator_on_weight_plane ρ q D hD (e i) (weight i) (hw i), map_sum]
    rw [Finset.sum_eq_single i]
    · rw [hdiag, im_generator_pair, neg_mul]
    · intro j _ hj
      exact horth i j (Ne.symm hj) _ _
    · simp
  simp only [v, hsum, Finset.sum_neg_distrib]
  ring

end CannasHarness.NativeTorusWeightReadout
