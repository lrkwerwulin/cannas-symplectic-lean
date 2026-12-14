import CannasHarness.Chapter11HoferNativeLemma20ActualComplexArgument

/-! Quantization, true angular lift monodromy, and uniqueness of a
positive ray crossing at winding +1. Signed angle, not contact area,
is used for the winding integer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

local notation "A" => nativeHoferLoopActualAngleLift
local notation "L" => nativeHoferLoopLogPrimitive
local notation "D" => nativeHoferLoopLogDerivative
local notation "W" => nativeHoferLoopActualWinding
local notation "k" => (2*Real.pi)

theorem native_hofer_loop_actual_winding_is_integer {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hPer : Function.Periodic q 1) : ∃ j : ℤ,W q dq=(j:ℝ) := by
  have hQ : q 1=q 0 := by simpa only [zero_add] using hPer 0
  have hE : Complex.exp (L q dq 1)=1 := by
    apply mul_left_cancel₀ (hN 0)
    calc
      q 0*Complex.exp (L q dq 1)=q 1 := (native_hofer_loop_actual_exp_of_log_primitive hq hc hN 1).symm
      _=q 0 := hQ
      _=q 0*1 := (mul_one _).symm
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp hE
  have hjI : (L q dq 1).im=(j:ℝ)*k := by
    simpa [Complex.mul_im] using congrArg Complex.im hj
  have hL0 : L q dq 0=0 := intervalIntegral.integral_same
  have hInc := native_hofer_loop_actual_winding_eq_angle_increment hq hc hN
  change Complex.arg (q 0)+(L q dq 1).im-(Complex.arg (q 0)+(L q dq 0).im)=k*W q dq at hInc
  rw [hL0,Complex.zero_im,add_zero] at hInc
  have hJ : k*W q dq=k*(j:ℝ) := by
    rw [mul_comm k (j:ℝ),←hjI]
    linarith only [hInc]
  exact ⟨j,mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hJ⟩

theorem native_hofer_loop_actual_angle_lift_monodromy {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hPer : Function.Periodic q 1) (t : ℝ) :
    A q dq (t+1)=A q dq t+k*W q dq := by
  have hDQ (s : ℝ) : dq (s+1)=dq s := by
    have hEq : (fun t=>q (t+1))=q := funext hPer
    have hh : HasDerivAt (fun t=>q (t+1)) (dq (s+1)) s := by
      simpa only [Function.comp_def,id_eq,one_smul] using (hq (s+1)).scomp s ((hasDerivAt_id s).add_const 1)
    rw [hEq] at hh
    exact hh.unique (hq s)
  have hP (s : ℝ) : D q dq (s+1)=D q dq s := by
    unfold nativeHoferLoopLogDerivative
    rw [hDQ,hPer]
  have hA := native_hofer_loop_actual_angle_lift_derivative hq hc hN
  have hC (s : ℝ) : HasDerivAt (fun t=>A q dq (t+1)-A q dq t) 0 s := by
    have hD : HasDerivAt (fun t=>A q dq (t+1)) (D q dq (s+1)).im s := by
      simpa only [Function.comp_def,id_eq,mul_one] using (hA (s+1)).comp s ((hasDerivAt_id s).add_const 1)
    exact (hD.sub (hA s)).congr_deriv (by rw [hP,sub_self])
  have hEq := native_hofer_loop_zero_actual_derivative_is_constant hC t 0
  change A q dq (t+1)-A q dq t=A q dq (0+1)-A q dq 0 at hEq
  rw [zero_add,native_hofer_loop_actual_winding_eq_angle_increment hq hc hN] at hEq
  exact sub_eq_iff_eq_add'.mp hEq

theorem native_hofer_loop_positive_angular_derivative_strict_mono {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hpos : ∀ t,0<(D q dq t).im) : StrictMono (A q dq) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(native_hofer_loop_actual_angle_lift_derivative hq hc hN t).deriv]
  exact hpos t

theorem native_hofer_loop_winding_one_phase_injOn_one_positive_turn {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hpos : ∀ t,0<(D q dq t).im) (hW : W q dq=1) :
    InjOn (fun s=>Complex.exp ((A q dq s : ℂ)*Complex.I)) (Ioc (0:ℝ) 1) := by
  let a := A q dq
  have hM := native_hofer_loop_positive_angular_derivative_strict_mono hq hc hN hpos
  have hCap : a 1-a 0=k := by
    rw [show a 1-a 0=k*W q dq from native_hofer_loop_actual_winding_eq_angle_increment hq hc hN,hW,mul_one]
  have hk : 0<k := mul_pos (by norm_num) Real.pi_pos
  have hNe (s t : ℝ) (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) (hst : s<t) :
      Complex.exp ((a s : ℂ)*Complex.I)≠Complex.exp ((a t : ℂ)*Complex.I) := by
    intro hh
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hh.symm
    have hjI : a t=a s+(j:ℝ)*k := by
      simpa [Complex.mul_im] using congrArg Complex.im hj
    have hlt : a s<a t := hM hst
    have hlo : a 0<a s := hM hs.1
    have hhi : a t≤a 1 := hM.monotone ht.2
    have hjPos : 0<(j:ℝ) := by
      by_contra hn
      have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hk.le
      linarith
    have hjOne : (1:ℝ)≤(j:ℝ) := by
      exact_mod_cast (show (1:ℤ)≤j from (Int.add_one_le_iff).mpr (Int.cast_pos.mp hjPos))
    have hK := mul_le_mul_of_nonneg_right hjOne hk.le
    rw [one_mul] at hK
    linarith
  intro s hs t ht heq
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (hNe s t hs ht h heq)
  · exact h
  · exact False.elim (hNe t s ht hs h heq.symm)

theorem native_hofer_loop_winding_one_crosses_each_actual_positive_ray_at_most_once {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hpos : ∀ t,0<(D q dq t).im) (hW : W q dq=1)
    {s t c : ℝ} (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) (hc0 : 0<c)
    (hRay : q t=(c:ℂ)*q s) : s=t := by
  let E := fun t=>Complex.exp ((A q dq t : ℂ)*Complex.I)
  have hNorm : ‖q t‖=c*‖q s‖ := by
    rw [hRay,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc0]
  have hP (s : ℝ) : q s=(‖q s‖:ℂ)*E s :=
    native_hofer_loop_actual_angle_lift_gives_true_phase hq hc hN s
  have hExp : E t=E s := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hN t)))
    calc
      (‖q t‖:ℂ)*E t=q t := (hP t).symm
      _=(c:ℂ)*q s := hRay
      _=(c:ℂ)*((‖q s‖:ℂ)*E s) := congrArg (fun z=>(c:ℂ)*z) (hP s)
      _=(‖q t‖:ℂ)*E s := by rw [hNorm,Complex.ofReal_mul,mul_assoc]
  exact (native_hofer_loop_winding_one_phase_injOn_one_positive_turn hq hc hN hpos hW ht hs hExp).symm

theorem native_hofer_loop_positive_winding_one_actual_loop_injOn {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    (hpos : ∀ t,0<(D q dq t).im) (hW : W q dq=1) : InjOn q (Ioc (0:ℝ) 1) := by
  intro s hs t ht h
  exact native_hofer_loop_winding_one_crosses_each_actual_positive_ray_at_most_once
    hq hc hN hpos hW hs ht (c:=1) zero_lt_one (by simpa only [Complex.ofReal_one,one_mul] using h.symm)

#print axioms native_hofer_loop_actual_winding_is_integer
#print axioms native_hofer_loop_actual_angle_lift_monodromy
#print axioms native_hofer_loop_positive_angular_derivative_strict_mono
#print axioms native_hofer_loop_winding_one_phase_injOn_one_positive_turn
#print axioms native_hofer_loop_winding_one_crosses_each_actual_positive_ray_at_most_once
#print axioms native_hofer_loop_positive_winding_one_actual_loop_injOn
end CannasHarness.Smooth.Ch11HoferNativeBubble
