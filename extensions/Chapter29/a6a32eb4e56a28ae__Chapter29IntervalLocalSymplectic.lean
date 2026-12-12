import CannasHarness.Chapter29IntervalPrincipalSlices

/-!
# Actual local symplectic pullback in the interval normalized slices

This module computes the actual real Fréchet derivative of the genuine
normalized two-coordinate slices, and pulls back the standard ambient
sum dx_i wedge dy_i. It does not substitute a supplied pullback formula
or assert a global reduced differential form.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices

def denominator (z : ℂ) : ℝ := 1+z.re^2+z.im^2

theorem denominator_eq (z : ℂ) : denominator z = 1+‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [denominator]
  ring

theorem denominator_pos (z : ℂ) : 0 < denominator z := by
  rw [denominator_eq]
  positivity

def radialDot (z h : ℂ) : ℝ := z.re*h.re+z.im*h.im

theorem hasFDerivAt_denominator (z : ℂ) :
    HasFDerivAt denominator
      ((2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM) z := by
  have hr : HasFDerivAt (fun q : ℂ ↦ q.re) Complex.reCLM z :=
    Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun q : ℂ ↦ q.im) Complex.imCLM z :=
    Complex.imCLM.hasFDerivAt
  have hc : HasFDerivAt (fun _ : ℂ ↦ (1 : ℝ)) (0 : ℂ →L[ℝ] ℝ) z :=
    hasFDerivAt_const _ _
  convert! (hc.add (hr.pow 2)).add (hi.pow 2) using 1
  first | rfl | simp [pow_one,nsmul_eq_mul]

theorem scale_sq_denominator {a b : ℝ} (hab : a < b) (z : ℂ) :
    (scale a b z)^2 * denominator z = (b-a)/Real.pi := by
  rw [denominator_eq,scale,Real.sq_sqrt]
  · exact div_mul_cancel₀ _ (by positivity)
  · exact le_of_lt (div_pos (div_pos (sub_pos.mpr hab) Real.pi_pos) (by positivity))

theorem scale_fderiv_apply {a b : ℝ} (hab : a < b) (z h : ℂ) :
    fderiv ℝ (scale a b) z h =
      -(scale a b z / denominator z) * radialDot z h := by
  have hs := ((contDiff_scale hab).differentiable (by norm_num)) z
  have hp := (hs.hasFDerivAt.pow 2).mul (hasFDerivAt_denominator z)
  have hc : HasFDerivAt (fun q : ℂ ↦ (scale a b q)^2 * denominator q)
      (0 : ℂ →L[ℝ] ℝ) z := by
    have hf : (fun q : ℂ ↦ (scale a b q)^2 * denominator q) =
        fun _ : ℂ ↦ (b-a)/Real.pi := funext (scale_sq_denominator hab)
    rw [hf]
    exact hasFDerivAt_const _ _
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L h) (hp.unique hc)
  simp only [add_apply,smul_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,zero_apply,
    smul_eq_mul,Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat] at he
  have hd : denominator z ≠ 0 := (denominator_pos z).ne'
  have hspos := scale_pos hab z
  have hr : 2*scale a b z ≠ 0 := by positivity
  have he' : 2*scale a b z *
      (fderiv ℝ (scale a b) z h * denominator z + scale a b z * radialDot z h) = 0 := by
    dsimp [radialDot]
    nlinarith [he]
  have hz := (mul_eq_zero.mp he').resolve_left hr
  field_simp [hd]
  nlinarith [hz]

def firstDirection (r d : ℝ) (z h : ℂ) : C2 := ![(d : ℂ),(d : ℂ)*z+(r : ℂ)*h]

def secondDirection (r d : ℝ) (z h : ℂ) : C2 := ![(d : ℂ)*z+(r : ℂ)*h,(d : ℂ)]

theorem firstSlice_fderiv {a b : ℝ} (hab : a < b) (z h : ℂ) :
    fderiv ℝ (firstSlice a b) z h =
      firstDirection (scale a b z) (fderiv ℝ (scale a b) z h) z h := by
  let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ (scale a b) z)
  have hs : HasFDerivAt (scale a b) (fderiv ℝ (scale a b) z) z :=
    (((contDiff_scale hab).differentiable (by norm_num)) z).hasFDerivAt
  have hr : HasFDerivAt (fun q : ℂ ↦ (scale a b q : ℂ)) R z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hs
  have hp := hr.mul (hasFDerivAt_id z)
  have H : HasFDerivAt (firstSlice a b)
      (ContinuousLinearMap.pi ![R,(scale a b z : ℂ) • ContinuousLinearMap.id ℝ ℂ + z • R]) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! hr using 1
    · convert! hp using 1
  rw [H.fderiv]
  funext i
  fin_cases i <;> simp [firstDirection,R,smul_eq_mul,mul_comm,add_comm]

theorem secondSlice_fderiv {a b : ℝ} (hab : a < b) (z h : ℂ) :
    fderiv ℝ (secondSlice a b) z h =
      secondDirection (scale a b z) (fderiv ℝ (scale a b) z h) z h := by
  let R : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ (scale a b) z)
  have hs : HasFDerivAt (scale a b) (fderiv ℝ (scale a b) z) z :=
    (((contDiff_scale hab).differentiable (by norm_num)) z).hasFDerivAt
  have hr : HasFDerivAt (fun q : ℂ ↦ (scale a b q : ℂ)) R z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hs
  have hp := hr.mul (hasFDerivAt_id z)
  have H : HasFDerivAt (secondSlice a b)
      (ContinuousLinearMap.pi ![(scale a b z : ℂ) • ContinuousLinearMap.id ℝ ℂ + z • R,R]) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! hp using 1
    · convert! hr using 1
  rw [H.fderiv]
  funext i
  fin_cases i <;> simp [secondDirection,R,smul_eq_mul,mul_comm,add_comm]

def planeArea (h k : ℂ) : ℝ := h.re*k.im-h.im*k.re

/-- The genuine standard form on complex two-space, sum dx_i wedge dy_i. -/
def ambientForm (v w : C2) : ℝ := planeArea (v 0) (w 0) + planeArea (v 1) (w 1)

theorem firstDirection_area (r : ℝ) (z h k : ℂ) :
    ambientForm
      (firstDirection r (-(r/denominator z)*radialDot z h) z h)
      (firstDirection r (-(r/denominator z)*radialDot z k) z k) =
        r^2/denominator z * planeArea h k := by
  simp only [ambientForm,firstDirection,planeArea,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im]
  field_simp [(denominator_pos z).ne']
  dsimp [denominator,radialDot]
  ring

theorem secondDirection_area (r : ℝ) (z h k : ℂ) :
    ambientForm
      (secondDirection r (-(r/denominator z)*radialDot z h) z h)
      (secondDirection r (-(r/denominator z)*radialDot z k) z k) =
        r^2/denominator z * planeArea h k := by
  rw [show ambientForm
      (secondDirection r (-(r/denominator z)*radialDot z h) z h)
      (secondDirection r (-(r/denominator z)*radialDot z k) z k) =
    ambientForm
      (firstDirection r (-(r/denominator z)*radialDot z h) z h)
      (firstDirection r (-(r/denominator z)*radialDot z k) z k) by
        simp [ambientForm,firstDirection,secondDirection,add_comm]]
  exact firstDirection_area r z h k

def localCoefficient (a b : ℝ) (z : ℂ) : ℝ := ((b-a)/Real.pi)/(denominator z)^2

def localForm (a b : ℝ) (z h k : ℂ) : ℝ := localCoefficient a b z * planeArea h k

theorem localCoefficient_eq {a b : ℝ} (hab : a < b) (z : ℂ) :
    (scale a b z)^2 / denominator z = localCoefficient a b z := by
  rw [localCoefficient,←scale_sq_denominator hab z]
  field_simp [(denominator_pos z).ne']

theorem firstSlice_pullback {a b : ℝ} (hab : a < b) (z h k : ℂ) :
    ambientForm (fderiv ℝ (firstSlice a b) z h) (fderiv ℝ (firstSlice a b) z k) =
      localForm a b z h k := by
  rw [firstSlice_fderiv hab z h,firstSlice_fderiv hab z k,
    scale_fderiv_apply hab z h,scale_fderiv_apply hab z k,firstDirection_area,
    localCoefficient_eq hab z]
  rfl

theorem secondSlice_pullback {a b : ℝ} (hab : a < b) (z h k : ℂ) :
    ambientForm (fderiv ℝ (secondSlice a b) z h) (fderiv ℝ (secondSlice a b) z k) =
      localForm a b z h k := by
  rw [secondSlice_fderiv hab z h,secondSlice_fderiv hab z k,
    scale_fderiv_apply hab z h,scale_fderiv_apply hab z k,secondDirection_area,
    localCoefficient_eq hab z]
  rfl

/-- Both actual normalized moment-level slices pull back the actual
ambient standard form to R²/(1+|z|²)² times dx wedge dy, where
R²=(b-a)/pi. This is an actual derivative computation, not a hypothesis. -/
theorem normalizedSlice_pullback {a b : ℝ} (hab : a < b) (i : Fin 2) (z h k : ℂ) :
    ambientForm
      (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) z h)
      (fderiv ℝ (fun w : ℂ ↦ (normalizedSlice hab i w).val) z k) =
        localForm a b z h k := by
  fin_cases i
  · simpa [normalizedSlice,firstSlicePoint] using firstSlice_pullback hab z h k
  · simpa [normalizedSlice,secondSlicePoint] using secondSlice_pullback hab z h k

theorem localCoefficient_pos {a b : ℝ} (hab : a < b) (z : ℂ) : 0 < localCoefficient a b z :=
  div_pos (div_pos (sub_pos.mpr hab) Real.pi_pos) (sq_pos_of_pos (denominator_pos z))

theorem planeArea_rotated (h : ℂ) : planeArea h (Complex.I*h) = ‖h‖^2 := by
  simp [planeArea,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]

theorem localForm_alternating (a b : ℝ) (z h : ℂ) : localForm a b z h h = 0 := by
  dsimp [localForm,planeArea]
  ring

/-- The explicitly computed local pullback has zero radical. -/
theorem localForm_nondegenerate {a b : ℝ} (hab : a < b) (z h : ℂ)
    (hh : ∀ k : ℂ, localForm a b z h k = 0) : h = 0 := by
  have he := hh (Complex.I*h)
  rw [localForm,planeArea_rotated] at he
  have hn := (mul_eq_zero.mp he).resolve_left (localCoefficient_pos hab z).ne'
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg h]

section NativeBilinear
/-- Native continuous real bilinear version of the actual plane area. -/
def planeAreaBilinear : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

@[simp] theorem planeAreaBilinear_apply (h k : ℂ) : planeAreaBilinear h k = planeArea h k := by
  simp [planeAreaBilinear,planeArea,smul_eq_mul]

def localBilinear (a b : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  localCoefficient a b z • planeAreaBilinear

@[simp] theorem localBilinear_apply (a b : ℝ) (z h k : ℂ) :
    localBilinear a b z h k = localForm a b z h k := by
  simp [localBilinear,localForm,smul_eq_mul]

theorem contDiff_localCoefficient (a b : ℝ) : ContDiff ℝ ∞ (localCoefficient a b) := by
  have hd : ContDiff ℝ ∞ denominator := by
    rw [show denominator = (fun z : ℂ ↦ 1+‖z‖^2) from funext denominator_eq]
    exact contDiff_const.add (contDiff_norm_sq ℂ)
  exact contDiff_const.div (hd.pow 2) (fun z ↦ pow_ne_zero 2 (denominator_pos z).ne')

theorem contDiff_localBilinear (a b : ℝ) : ContDiff ℝ ∞ (localBilinear a b) := by
  letI : IsBoundedSMul ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := by
    convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) using 1
  exact (contDiff_localCoefficient a b).smul contDiff_const

theorem localBilinear_alternating (a b : ℝ) (z h : ℂ) : localBilinear a b z h h = 0 := by
  rw [localBilinear_apply]
  exact localForm_alternating a b z h

theorem localBilinear_nondegenerate {a b : ℝ} (hab : a < b) (z h : ℂ)
    (hh : ∀ k : ℂ, localBilinear a b z h k = 0) : h = 0 :=
  localForm_nondegenerate hab z h (fun k ↦ by simpa only [localBilinear_apply] using hh k)

end NativeBilinear

end CannasHarness.Chapter29IntervalLocalSymplectic
