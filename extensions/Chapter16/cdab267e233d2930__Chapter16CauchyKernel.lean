import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! Actual normalized one-variable Cauchy kernel for the16.5 local
bar-partial bottleneck. Local L1, smoothness off its singular point, actual
bar-partial zero off the origin and exact circle mass are proved. These
are NOT a distributional delta identity or an inhomogeneous solver. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch16CauchyKernel

def cauchyKernel (z : ℂ) : ℂ := (Real.pi : ℂ)⁻¹ * z⁻¹

/-- Native real Wirtinger derivative coefficient, not a complex derivative. -/
def dbarDerivative : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)) +
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ Complex.I))

def dbarScalar (f : ℂ → ℂ) (z : ℂ) : ℂ := dbarDerivative (fderiv ℝ f z)

theorem dbarDerivative_apply (D : ℂ →L[ℝ] ℂ) :
    dbarDerivative D = (1/2 : ℂ) * (D 1 + Complex.I * D Complex.I) := by
  change ((1/2 : ℝ) : ℂ) * (D 1 + Complex.I * D Complex.I) = _
  norm_num

/-- 1/z has its actual Lebesgue/Haar local integrability in real dimension2. -/
theorem inverse_locallyIntegrable : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (E := ℂ) (F := ℂ) (μ := volume)
    (C := 1) (α := 1) (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex]) ?_ ?_
  · filter_upwards with z
    simp [norm_inv,Real.rpow_neg_one]
  · exact measurable_inv.aestronglyMeasurable

theorem kernel_locallyIntegrable : LocallyIntegrable cauchyKernel volume := by
  change LocallyIntegrable ((Real.pi : ℂ)⁻¹ • (fun z : ℂ => z⁻¹)) volume
  exact inverse_locallyIntegrable.smul (Real.pi : ℂ)⁻¹

theorem kernel_contDiffAt {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ cauchyKernel z := by
  have h : ContDiffAt ℂ ∞ cauchyKernel z := contDiffAt_const.mul (contDiffAt_id.inv hz)
  exact h.restrict_scalars ℝ

/-- The genuine actual real Wirtinger coefficient vanishes away from0. -/
theorem kernel_dbar_zero {z : ℂ} (hz : z ≠ 0) : dbarScalar cauchyKernel z = 0 := by
  have hh : ContDiffAt ℂ ∞ cauchyKernel z := contDiffAt_const.mul (contDiffAt_id.inv hz)
  have h : DifferentiableAt ℂ cauchyKernel z := hh.differentiableAt (by simp)
  unfold dbarScalar
  rw [h.fderiv_restrictScalars ℝ,dbarDerivative_apply]
  let D := fderiv ℂ cauchyKernel z
  have hi : D Complex.I = Complex.I * D 1 := by
    simpa using D.map_smul Complex.I (1 : ℂ)
  change (1/2 : ℂ) * (D 1 + Complex.I * D Complex.I) = 0
  rw [hi,← mul_assoc,Complex.I_mul_I]
  ring

/-- Exact normalization of the actual circle integral. This boundary
mass alone does not assert a distributional delta identity. -/
theorem kernel_circle_mass (c : ℂ) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(c,R), cauchyKernel (z-c)) = 2 * Complex.I := by
  change (∮ z in C(c,R), (Real.pi : ℂ)⁻¹ * (z-c)⁻¹) = _
  rw [circleIntegral.integral_const_mul,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR)]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    (Real.pi : ℂ)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I) =
        (2 * Complex.I) * ((Real.pi : ℂ)⁻¹ * (Real.pi : ℂ)) := by ring
    _ = 2 * Complex.I := by rw [inv_mul_cancel₀ hp,mul_one]

#print axioms inverse_locallyIntegrable
#print axioms kernel_locallyIntegrable
#print axioms kernel_contDiffAt
#print axioms kernel_dbar_zero
#print axioms kernel_circle_mass
end CannasHarness.Smooth.Ch16CauchyKernel
