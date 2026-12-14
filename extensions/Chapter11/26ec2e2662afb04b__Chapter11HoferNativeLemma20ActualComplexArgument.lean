import CannasHarness.Chapter11HoferNativeBishopS3AffineActualCharacteristicLeaves

/-! From a true nowhere-zero complex path, construct its angular
lift by integrating its logarithmic derivative. In particular no
argument branch is required along the path. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeHoferLoopLogDerivative (q dq : ℝ→ℂ) (t : ℝ) : ℂ := dq t/q t

def nativeHoferLoopLogPrimitive (q dq : ℝ→ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t,nativeHoferLoopLogDerivative q dq s

def nativeHoferLoopActualAngleLift (q dq : ℝ→ℂ) (t : ℝ) : ℝ :=
  Complex.arg (q 0)+(nativeHoferLoopLogPrimitive q dq t).im

def nativeHoferLoopActualWinding (q dq : ℝ→ℂ) : ℝ :=
  (∫ s in (0:ℝ)..1,(nativeHoferLoopLogDerivative q dq s).im)/(2*Real.pi)

theorem native_hofer_loop_log_derivative_continuous {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) :
    Continuous (nativeHoferLoopLogDerivative q dq) :=
  hc.div (continuous_iff_continuousAt.mpr (fun t=>(hq t).continuousAt)) hN

theorem native_hofer_loop_actual_log_primitive_derivative {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (t : ℝ) :
    HasDerivAt (nativeHoferLoopLogPrimitive q dq) (nativeHoferLoopLogDerivative q dq t) t := by
  have h := native_hofer_loop_log_derivative_continuous hq hc hN
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem native_hofer_loop_exp_has_real_parameter_derivative {g : ℝ→ℂ} {b : ℂ} {t : ℝ}
    (h : HasDerivAt g b t) :
    HasDerivAt (fun s=>Complex.exp (g s)) (b*Complex.exp (g t)) t := by
  have he := (Complex.hasDerivAt_exp (g t)).scomp t h
  exact he

theorem native_hofer_loop_zero_actual_derivative_is_constant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ→E}
    (hf : ∀ t,HasDerivAt f 0 t) (s t : ℝ) : f s=f t := by
  exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun x _=>(hf x).differentiableAt.differentiableWithinAt)
    (fun x _=>(hf x).deriv) (mem_univ s) (mem_univ t)

theorem native_hofer_loop_actual_exp_of_log_primitive {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) (t : ℝ) :
    q t=q 0*Complex.exp (nativeHoferLoopLogPrimitive q dq t) := by
  let L := nativeHoferLoopLogPrimitive q dq
  let F := fun s=>q s*Complex.exp (-L s)
  have hNL (s : ℝ) : HasDerivAt (fun x=>-L x) (-(dq s/q s)) s :=
    (native_hofer_loop_actual_log_primitive_derivative hq hc hN s).neg
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    refine ((hq s).mul (native_hofer_loop_exp_has_real_parameter_derivative (hNL s))).congr_deriv ?_
    change dq s*Complex.exp (-L s)+q s*(-(dq s/q s)*Complex.exp (-L s))=0
    field_simp [hN s]
    ring
  have hL0 : L 0=0 := intervalIntegral.integral_same
  have hSame : F t=q 0 := by
    rw [native_hofer_loop_zero_actual_derivative_is_constant hF t 0]
    simp [F,hL0]
  calc
    q t=(q t*Complex.exp (-L t))*Complex.exp (L t) := by
      rw [mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    _=q 0*Complex.exp (L t) := congrArg (fun w=>w*Complex.exp (L t)) hSame

theorem native_hofer_loop_actual_angle_lift_gives_true_phase {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) (t : ℝ) :
    q t=(‖q t‖ : ℂ)*Complex.exp ((nativeHoferLoopActualAngleLift q dq t : ℂ)*Complex.I) := by
  let L := nativeHoferLoopLogPrimitive q dq
  let a := Complex.arg (q 0)
  have hRep := native_hofer_loop_actual_exp_of_log_primitive hq hc hN t
  have hR : ‖q t‖=‖q 0‖*Real.exp (L t).re := by
    calc
      _=‖q 0*Complex.exp (L t)‖ := congrArg norm hRep
      _=_ := by rw [norm_mul,Complex.norm_exp]
  have hEx : Complex.exp (L t)=(Real.exp (L t).re : ℂ)*Complex.exp ((L t).im*Complex.I) := by
    rw [Complex.ofReal_exp,←Complex.exp_add,Complex.re_add_im]
  have hArg : (nativeHoferLoopActualAngleLift q dq t : ℂ)*Complex.I=
      a*Complex.I+(L t).im*Complex.I := by
    change (((a+(L t).im : ℝ):ℂ)*Complex.I)=_
    push_cast
    ring
  calc
    q t=q 0*Complex.exp (L t) := hRep
    _=((‖q 0‖ : ℂ)*Complex.exp (a*Complex.I))*
        ((Real.exp (L t).re : ℂ)*Complex.exp ((L t).im*Complex.I)) :=
      congrArg₂ (·*·) (Complex.norm_mul_exp_arg_mul_I (q 0)).symm hEx
    _=_ := by rw [hArg,Complex.exp_add,hR,Complex.ofReal_mul]; ring

theorem native_hofer_loop_actual_angle_lift_derivative {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) (t : ℝ) :
    HasDerivAt (nativeHoferLoopActualAngleLift q dq) (nativeHoferLoopLogDerivative q dq t).im t :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (native_hofer_loop_actual_log_primitive_derivative hq hc hN t)).const_add (Complex.arg (q 0))

theorem native_hofer_loop_actual_winding_eq_angle_increment {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) :
    nativeHoferLoopActualAngleLift q dq 1-nativeHoferLoopActualAngleLift q dq 0=
      (2*Real.pi)*nativeHoferLoopActualWinding q dq := by
  let L := nativeHoferLoopLogPrimitive q dq
  let D := nativeHoferLoopLogDerivative q dq
  have hI : (∫ s in (0:ℝ)..1,(D s).im)=(L 1).im :=
    Complex.imCLM.intervalIntegral_comp_comm ((native_hofer_loop_log_derivative_continuous hq hc hN).intervalIntegrable 0 1)
  have h0 : L 0=0 := intervalIntegral.integral_same
  change Complex.arg (q 0)+(L 1).im-(Complex.arg (q 0)+(L 0).im)=
    (2*Real.pi)*((∫ s in (0:ℝ)..1,(D s).im)/(2*Real.pi))
  rw [h0,Complex.zero_im,add_zero,hI]
  have hk : (2*Real.pi)≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_comm,div_mul_cancel₀ _ hk]
  ring

#print axioms native_hofer_loop_actual_log_primitive_derivative
#print axioms native_hofer_loop_actual_exp_of_log_primitive
#print axioms native_hofer_loop_actual_angle_lift_gives_true_phase
#print axioms native_hofer_loop_actual_angle_lift_derivative
#print axioms native_hofer_loop_actual_winding_eq_angle_increment
end CannasHarness.Smooth.Ch11HoferNativeBubble
