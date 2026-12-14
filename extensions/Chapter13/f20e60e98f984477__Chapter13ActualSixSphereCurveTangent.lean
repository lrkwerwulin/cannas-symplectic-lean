import CannasHarness.Chapter13ActualSixSphereEmbeddedComplex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Actual unit-sphere curve velocities measure the whole embedded fiber

An explicit globally smooth rational curve on the same Euclidean sphere realizes every vector
in the derivative kernel. Conversely, differentiation of the literal fixed level rules out
every vector outside the kernel. This gives a genuine geometric characterization without
claiming that the stock manifold tangent bundle has already been compared.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

private def s6CurveScale (v : E7) : ℝ := ⟪v,v⟫ / 4
private def s6CayleyDen (v : E7) (t : ℝ) : ℝ := 1 + s6CurveScale v * t^2
private def s6CayleyCos (v : E7) (t : ℝ) : ℝ :=
  (1 - s6CurveScale v * t^2) / s6CayleyDen v t
private def s6CayleySinCoeff (v : E7) (t : ℝ) : ℝ := t / s6CayleyDen v t

private theorem s6_cayley_den_pos (v : E7) (t : ℝ) : 0 < s6CayleyDen v t := by
  have ha : 0 ≤ s6CurveScale v :=
    div_nonneg (real_inner_self_nonneg) (by norm_num)
  unfold s6CayleyDen
  linarith [mul_nonneg ha (sq_nonneg t)]

/-- Rational, ray-normalized circle through the true point in the true ascribed direction. -/
def actualS6CayleyCurve (p : ActualS6) (v : E7) (t : ℝ) : E7 :=
  s6CayleyCos v t • (p : E7) + s6CayleySinCoeff v t • v

theorem actual_six_sphere_cayley_curve_zero (p : ActualS6) (v : E7) :
    actualS6CayleyCurve p v 0 = (p : E7) := by
  simp [actualS6CayleyCurve, s6CayleyCos, s6CayleySinCoeff, s6CayleyDen]

theorem actual_six_sphere_cayley_curve_smooth (p : ActualS6) (v : E7) :
    ContDiff ℝ ∞ (actualS6CayleyCurve p v) := by
  have ht : ContDiff ℝ ∞ (fun t : ℝ => s6CurveScale v * t^2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  have hd : ContDiff ℝ ∞ (s6CayleyDen v) := contDiff_const.add ht
  have hA : ContDiff ℝ ∞ (s6CayleyCos v) :=
    (contDiff_const.sub ht).div hd (fun t => (s6_cayley_den_pos v t).ne')
  have hB : ContDiff ℝ ∞ (s6CayleySinCoeff v) :=
    contDiff_id.div hd (fun t => (s6_cayley_den_pos v t).ne')
  exact (hA.smul_const (p : E7)).add (hB.smul_const v)

theorem actual_six_sphere_cayley_curve_mem (p : ActualS6) (v : E7)
    (hv : v ∈ actualS6EmbeddedTangent p) (t : ℝ) :
    actualS6CayleyCurve p v t ∈ Metric.sphere (0 : E7) 1 := by
  have hperp : ⟪(p : E7),v⟫ = 0 := (actual_six_sphere_tangent_iff p v).mp hv
  have hrev : ⟪v,(p : E7)⟫ = 0 := by rw [real_inner_comm, hperp]
  have hc : ⟪actualS6CayleyCurve p v t,actualS6CayleyCurve p v t⟫ = 1 := by
    simp only [actualS6CayleyCurve, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, actual_six_sphere_inner_self, hperp, hrev, mul_zero,
      zero_add, add_zero, mul_one]
    have hd := (s6_cayley_den_pos v t).ne'
    unfold s6CayleyCos s6CayleySinCoeff
    field_simp [hd]
    unfold s6CayleyDen s6CurveScale
    ring
  have hs : ‖actualS6CayleyCurve p v t‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hc, one_pow]
  have hn : ‖actualS6CayleyCurve p v t‖ = 1 :=
    (pow_left_strictMonoOn₀ (n := 2) (by decide)).injOn (norm_nonneg _) zero_le_one hs
  simpa [Metric.mem_sphere, dist_zero_right] using hn

theorem actual_six_sphere_cayley_curve_deriv (p : ActualS6) (v : E7) :
    HasDerivAt (actualS6CayleyCurve p v) v 0 := by
  have ht : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have ht2 : HasDerivAt (fun t : ℝ => t^2) 0 0 := by simpa using! ht.fun_pow 2
  have hu : HasDerivAt (fun t : ℝ => s6CurveScale v * t^2) 0 0 := by
    simpa using! ht2.const_mul (s6CurveScale v)
  have hDen1 : s6CayleyDen v 0 = 1 := by simp [s6CayleyDen]
  have hd : HasDerivAt (s6CayleyDen v) 0 0 := by
    simpa only [s6CayleyDen, zero_add] using! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hu
  have hNumA : HasDerivAt (fun t : ℝ => 1 - s6CurveScale v * t^2) 0 0 := by
    simpa using! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hu
  have hA : HasDerivAt (s6CayleyCos v) 0 0 := by
    simpa [s6CayleyCos, hDen1] using! hNumA.fun_div hd ((s6_cayley_den_pos v 0).ne')
  have hB : HasDerivAt (s6CayleySinCoeff v) 1 0 := by
    simpa [s6CayleySinCoeff, hDen1] using! ht.fun_div hd ((s6_cayley_den_pos v 0).ne')
  simpa only [actualS6CayleyCurve, zero_smul, one_smul, zero_add] using!
    (hA.smul_const (p : E7)).fun_add (hB.smul_const v)

theorem actual_six_sphere_curve_velocity_tangent (p : ActualS6)
    (c : ℝ → E7) (v : E7) (h0 : c 0 = (p : E7))
    (hc : ∀ t : ℝ, c t ∈ Metric.sphere (0 : E7) 1)
    (hd : HasDerivAt c v 0) : v ∈ actualS6EmbeddedTangent p := by
  have hdiff := (actual_seven_norm_sq_hasFDerivAt (c 0)).comp_hasDerivAt 0 hd
  have hfun : ((fun x : E7 => ‖x‖^2) ∘ c) = (fun _ : ℝ => (1 : ℝ)) := by
    funext t
    have h := actual_six_sphere_norm (⟨c t, hc t⟩ : ActualS6)
    change ‖c t‖ = 1 at h
    simp [Function.comp, h]
  rw [hfun, h0] at hdiff
  have hv : ((2 : ℝ) • innerSL ℝ (p : E7)) v = 0 :=
    hdiff.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  change fderiv ℝ (fun z : E7 => ‖z‖^2) (p : E7) v = 0
  rw [(actual_seven_norm_sq_hasFDerivAt (p : E7)).fderiv]
  exact hv

/-- Exact geometric tangent characterization, with even globally smooth realizing curves. -/
theorem actual_six_sphere_tangent_iff_curve_velocity (p : ActualS6) (v : E7) :
    v ∈ actualS6EmbeddedTangent p ↔
      ∃ c : ℝ → E7, ContDiff ℝ ∞ c ∧ c 0 = (p : E7) ∧
        (∀ t : ℝ, c t ∈ Metric.sphere (0 : E7) 1) ∧ HasDerivAt c v 0 := by
  constructor
  · intro hv
    exact ⟨actualS6CayleyCurve p v, actual_six_sphere_cayley_curve_smooth p v,
      actual_six_sphere_cayley_curve_zero p v, actual_six_sphere_cayley_curve_mem p v hv,
      actual_six_sphere_cayley_curve_deriv p v⟩
  · rintro ⟨c, _, h0, hc, hd⟩
    exact actual_six_sphere_curve_velocity_tangent p c v h0 hc hd

#print axioms actualS6CayleyCurve
#print axioms actual_six_sphere_cayley_curve_zero
#print axioms actual_six_sphere_cayley_curve_smooth
#print axioms actual_six_sphere_cayley_curve_mem
#print axioms actual_six_sphere_cayley_curve_deriv
#print axioms actual_six_sphere_curve_velocity_tangent
#print axioms actual_six_sphere_tangent_iff_curve_velocity
end CannasHarness.Chapter13ActualSixSphere
