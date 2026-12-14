import CannasHarness.Chapter17ActualPuncturedPotentialProper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The native complex line, regarded as a real manifold: the genuine
potential has the unchanged standard Kähler tensor away from zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Ch17ActualPuncturedPotential

def realPair (u v : ℂ) : ℝ := u.re*v.re + u.im*v.im

private theorem realPair_comm (u v : ℂ) : realPair u v = realPair v u := by
  simp [realPair,mul_comm]

private def normSqGradient (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM

private theorem normSqGradient_eval (z v : ℂ) : normSqGradient z v = 2*realPair z v := by
  simp [normSqGradient,realPair,smul_eq_mul]
  ring

private theorem normSq_hasFDerivAt (z : ℂ) : HasFDerivAt Complex.normSq (normSqGradient z) z := by
  have hx : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hy : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hG : normSqGradient z =
      (z.re • Complex.reCLM + z.re • Complex.reCLM) +
      (z.im • Complex.imCLM + z.im • Complex.imCLM) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [normSqGradient,smul_eq_mul]
    ring
  change HasFDerivAt (fun w : ℂ => w.re*w.re + w.im*w.im) (normSqGradient z) z
  rw [hG]
  exact (hx.mul hx).add (hy.mul hy)

theorem scalarPotential_contDiffOn_puncture :
    ContDiffOn ℝ ∞ scalarPotential {z : ℂ | z ≠ 0} := by
  have h : ContDiff ℝ ∞ Complex.normSq := by
    have hR : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have hI : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    exact (hR.mul hR).add (hI.mul hI)
  intro z hz
  exact (h.contDiffAt.add (h.contDiffAt.log (ne_of_gt (Complex.normSq_pos.mpr hz)))).contDiffWithinAt

private theorem scalarPotential_hasFDerivAt {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt scalarPotential
      ((1+(Complex.normSq z)⁻¹) • normSqGradient z) z := by
  rw [add_smul,one_smul]
  exact (normSq_hasFDerivAt z).add
    ((normSq_hasFDerivAt z).log (ne_of_gt (Complex.normSq_pos.mpr hz)))

/-- Differentiate the genuine first real differential in a fixed slot. -/
def nativeRealHessianSlot (ρ : ℂ → ℝ) (z u v : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ ρ w v) z u

private theorem normSqGradient_fixedSlot_hasFDerivAt (z v : ℂ) :
    HasFDerivAt (fun w => normSqGradient w v) (normSqGradient v) z := by
  apply (normSqGradient v).hasFDerivAt.congr_of_eventuallyEq
  exact Eventually.of_forall (fun w => by
    change normSqGradient w v = normSqGradient v w
    rw [normSqGradient_eval w v,normSqGradient_eval v w,realPair_comm w v])

theorem actual_punctured_hessian_formula {z : ℂ} (hz : z ≠ 0) (u v : ℂ) :
    nativeRealHessianSlot scalarPotential z u v =
      (1+(Complex.normSq z)⁻¹)*(2*realPair u v)
        - (2*realPair z u)*(2*realPair z v)/(Complex.normSq z)^2 := by
  have hS : Complex.normSq z ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  have hinv : HasFDerivAt (fun w : ℂ => (Complex.normSq w)⁻¹)
      ((-((Complex.normSq z)^2)⁻¹) • normSqGradient z) z :=
    (hasDerivAt_inv hS).comp_hasFDerivAt z (normSq_hasFDerivAt z)
  have hc : HasFDerivAt (fun w : ℂ => (1 : ℝ)+(Complex.normSq w)⁻¹)
      ((-((Complex.normSq z)^2)⁻¹) • normSqGradient z) z :=
    (hasFDerivAt_const_add_iff (f := fun w : ℂ => (Complex.normSq w)⁻¹) (1 : ℝ)).2 hinv
  have H := hc.mul (normSqGradient_fixedSlot_hasFDerivAt z v)
  have hNear : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 :=
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).mem_nhds hz
  have hG : (fun w => fderiv ℝ scalarPotential w v) =ᶠ[𝓝 z]
      ((fun w : ℂ => (1 : ℝ)+(Complex.normSq w)⁻¹) * (fun w => normSqGradient w v)) := by
    filter_upwards [hNear] with w hw
    rw [(scalarPotential_hasFDerivAt hw).fderiv]
    rfl
  rw [nativeRealHessianSlot,(H.congr_of_eventuallyEq hG).fderiv]
  change (1+(Complex.normSq z)⁻¹)*normSqGradient v u +
      normSqGradient z v * (-((Complex.normSq z)^2)⁻¹*normSqGradient z u) = _
  rw [normSqGradient_eval v u,normSqGradient_eval z v,normSqGradient_eval z u,
    realPair_comm v u,div_eq_mul_inv]
  ring

/-- Coefficient on the genuine real tangent pair of the normalized
real exterior derivative of d^cρ. Here d^cρ=-dρ ∘ (i·).
In complex dimension one this equals the evaluation of i∂∂barρ/2.
The definition is the actual antisymmetrized derivative of the two slots. -/
def normalizedDdcPair (ρ : ℂ → ℝ) (z u v : ℂ) : ℝ :=
  (nativeRealHessianSlot ρ z v (Complex.I*u) -
    nativeRealHessianSlot ρ z u (Complex.I*v))/4

private theorem pairRotationDifference (u v : ℂ) :
    realPair v (Complex.I*u) - realPair u (Complex.I*v) =
      2*(u.re*v.im-u.im*v.re) := by
  simp [realPair,Complex.mul_re,Complex.mul_im]
  ring

private theorem pairRotationProductDifference (z u v : ℂ) :
    realPair z v * realPair z (Complex.I*u) -
      realPair z u * realPair z (Complex.I*v) =
      Complex.normSq z * (u.re*v.im-u.im*v.re) := by
  simp [realPair,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem actual_punctured_normalized_ddc (z : ℂ) (hz : z ≠ 0) (u v : ℂ) :
    normalizedDdcPair scalarPotential z u v = u.re*v.im-u.im*v.re := by
  have hS : Complex.normSq z ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  calc
    normalizedDdcPair scalarPotential z u v =
      ((1+(Complex.normSq z)⁻¹)*2*
          (realPair v (Complex.I*u) - realPair u (Complex.I*v)) -
        4*(realPair z v * realPair z (Complex.I*u) -
          realPair z u * realPair z (Complex.I*v))/(Complex.normSq z)^2)/4 := by
      rw [normalizedDdcPair,actual_punctured_hessian_formula hz,
        actual_punctured_hessian_formula hz]
      ring
    _ = u.re*v.im-u.im*v.re := by
      rw [pairRotationDifference,pairRotationProductDifference]
      generalize Complex.normSq z = s at hS ⊢
      (field_simp [hS]; ring)

/-- The literal mixed Wirtinger coefficient written through the
genuine real Hessian in the real and imaginary unit directions. -/
def mixedWirtinger (ρ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨(nativeRealHessianSlot ρ z 1 1 + nativeRealHessianSlot ρ z Complex.I Complex.I)/4,
    (nativeRealHessianSlot ρ z 1 Complex.I - nativeRealHessianSlot ρ z Complex.I 1)/4⟩

theorem actual_punctured_mixed_Wirtinger (z : ℂ) (hz : z ≠ 0) :
    mixedWirtinger scalarPotential z = 1 := by
  have hS : Complex.normSq z ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hz)
  apply Complex.ext
  · change (nativeRealHessianSlot scalarPotential z 1 1 +
      nativeRealHessianSlot scalarPotential z Complex.I Complex.I)/4 = 1
    have hA : realPair (1 : ℂ) 1 + realPair Complex.I Complex.I = 2 := by
      norm_num [realPair]
    have hB : realPair z 1 * realPair z 1 + realPair z Complex.I * realPair z Complex.I =
        Complex.normSq z := by simp [realPair,Complex.normSq_apply]
    calc
      (nativeRealHessianSlot scalarPotential z 1 1 +
          nativeRealHessianSlot scalarPotential z Complex.I Complex.I)/4 =
        ((1+(Complex.normSq z)⁻¹)*2*(realPair (1 : ℂ) 1 + realPair Complex.I Complex.I) -
          4*(realPair z 1 * realPair z 1 + realPair z Complex.I * realPair z Complex.I)/
            (Complex.normSq z)^2)/4 := by
        rw [actual_punctured_hessian_formula hz,actual_punctured_hessian_formula hz]
        ring
      _ = 1 := by
        rw [hA,hB]
        generalize Complex.normSq z = s at hS ⊢
        (field_simp [hS]; ring)
  · change (nativeRealHessianSlot scalarPotential z 1 Complex.I -
      nativeRealHessianSlot scalarPotential z Complex.I 1)/4 = 0
    rw [actual_punctured_hessian_formula hz,actual_punctured_hessian_formula hz]
    simp [realPair,mul_comm]

theorem actual_punctured_levi_positive (z : ℂ) (hz : z ≠ 0) (v : ℂ) (hv : v ≠ 0) :
    0 < normalizedDdcPair scalarPotential z v (Complex.I*v) := by
  rw [actual_punctured_normalized_ddc z hz v (Complex.I*v)]
  have hp : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hp ⊢
  linarith

#print axioms scalarPotential_contDiffOn_puncture
#print axioms actual_punctured_hessian_formula
#print axioms actual_punctured_normalized_ddc
#print axioms actual_punctured_mixed_Wirtinger
#print axioms actual_punctured_levi_positive

end CannasHarness.Ch17ActualPuncturedPotential
