import CannasHarness.Chapter28RelativeCornerPhaseAngle
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
open CannasHarness.Chapter28RelativeCornerPhaseAngle

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The anchor-independent logarithmic angular differential in book
units. Multiplication by w⁻¹ is on the complex output only. -/
def actualPeriodOneAngleDifferential (w : ℂ) (B : E→L[ℝ]ℂ) : E→L[ℝ]ℝ :=
  ((2*Real.pi)⁻¹:ℝ) • Complex.imCLM.comp (w⁻¹ • B)

theorem actualPeriodOneAngleDifferential_apply (w : ℂ) (B : E→L[ℝ]ℂ) (v : E) :
    actualPeriodOneAngleDifferential w B v=((w⁻¹*B v).im)/(2*Real.pi) := by
  change ((2*Real.pi)⁻¹:ℝ)*(w⁻¹*B v).im=((w⁻¹*B v).im)/(2*Real.pi)
  rw [div_eq_mul_inv,mul_comm]

/-- The true within derivative of the actual period-one lift. It is
computed from the native complex logarithm, including on a boundary,
and is independent of the original anchor. -/
theorem cornerPeriodOneLift_hasFDerivWithinAt
    (a : E→ι→ℂ) (c q : E) (i : ι) (S : Set E)
    (B : E→L[ℝ]ℂ)
    (hB : HasFDerivWithinAt (fun x ↦ a x i) B S q)
    (hS : cornerPhaseRatio a c q i∈Complex.slitPlane) :
    HasFDerivWithinAt (fun x ↦ cornerPeriodOneLift a c x i)
      (actualPeriodOneAngleDifferential (a q i) B) S q := by
  let k : ℂ := (a c i)⁻¹
  let F := fun x ↦ cornerPhaseRatio a c x i
  have hk : k≠0 := by
    intro h
    have h' := Complex.slitPlane_ne_zero hS
    apply h'
    change k*a q i=0
    rw [h,zero_mul]
  have hF : HasFDerivWithinAt F (k•B) S q := hB.const_smul k
  have hL := (Complex.hasStrictFDerivAt_log_real hS).hasFDerivAt.comp_hasFDerivWithinAt q hF
  have hIm := Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt q hL
  have hD := hIm.const_smul ((2*Real.pi)⁻¹:ℝ)
  have hf (x : E) :
      cornerPeriodOneLift a c x i=((2*Real.pi)⁻¹:ℝ) • Complex.imCLM (Complex.log (F x)) := by
    unfold cornerPeriodOneLift
    rw [Complex.imCLM_apply,Complex.log_im]
    change Complex.arg (F x)/(2*Real.pi)=((2*Real.pi)⁻¹:ℝ)*Complex.arg (F x)
    rw [div_eq_mul_inv,mul_comm]
  have hA := hD.congr (fun x _ ↦ hf x) (hf q)
  apply hA.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change ((2*Real.pi)⁻¹:ℝ)*(((k*a q i)⁻¹)*(k*B v)).im =
    ((2*Real.pi)⁻¹:ℝ)*((a q i)⁻¹*B v).im
  have h : ((k*a q i)⁻¹)*(k*B v)=(a q i)⁻¹*B v := by
    rw [mul_inv_rev]
    calc
      (a q i)⁻¹*k⁻¹*(k*B v)=(a q i)⁻¹*(k⁻¹*k)*B v := by ring
      _=(a q i)⁻¹*B v := by rw [inv_mul_cancel₀ hk,mul_one]
  rw [h]

/-- Differential comparison does not require choosing any derivative
of a branch across the negative real axis. These are the actual two
derivatives on their shared within-domain. -/
theorem cornerPeriodOneLift_centers_same_withinDerivative
    (a : E→ι→ℂ) (c c' q : E) (i : ι) (S : Set E)
    (hU : UniqueDiffWithinAt ℝ S q) (B : E→L[ℝ]ℂ)
    (hB : HasFDerivWithinAt (fun x ↦ a x i) B S q)
    (hC : cornerPhaseRatio a c q i∈Complex.slitPlane)
    (hC' : cornerPhaseRatio a c' q i∈Complex.slitPlane) :
    fderivWithin ℝ (fun x ↦ cornerPeriodOneLift a c x i) S q =
      fderivWithin ℝ (fun x ↦ cornerPeriodOneLift a c' x i) S q :=
  ((cornerPeriodOneLift_hasFDerivWithinAt a c q i S B hB hC).fderivWithin hU).trans
    ((cornerPeriodOneLift_hasFDerivWithinAt a c' q i S B hB hC').fderivWithin hU).symm
end CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
