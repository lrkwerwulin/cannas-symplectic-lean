import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Cannas da Silva §18.4 PDF118 b005, explicit harmonic oscillator.
The actual positive-mass, positive-spring phase flow and its sharp
return lattice on every nonzero original real phase point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Function Complex
open scoped ContDiff
namespace CannasHarness.Chapter18ActualOscillatorFlow

abbrev Phase := ℝ × ℝ

def springScale (m k : ℝ) : ℝ := Real.sqrt (m*k)
def frequency (m k : ℝ) : ℝ := springScale m k / m
def period (m k : ℝ) : ℝ := 2*Real.pi / frequency m k

theorem springScale_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < springScale m k :=
  Real.sqrt_pos.2 (mul_pos hm hk)

theorem springScale_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    springScale m k ^ 2 = m*k :=
  Real.sq_sqrt (mul_nonneg hm.le hk.le)

theorem frequency_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < frequency m k :=
  div_pos (springScale_pos hm hk) hm

private theorem frequency_eq_div_scale {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    frequency m k = k / springScale m k := by
  unfold frequency
  apply (div_eq_div_iff hm.ne' (springScale_pos hm hk).ne').2
  rw [← pow_two,springScale_sq hm hk,mul_comm]

/-- Real position and momentum, with clockwise physical rotation
encoded as positive complex rotation using the actual sign of p. -/
def encode (b : ℝ) (x : Phase) : ℂ := ⟨b*x.1,-x.2⟩
def decode (b : ℝ) : ℂ →L[ℝ] Phase :=
  ((b⁻¹ : ℝ) • Complex.reCLM).prod (-Complex.imCLM)

theorem decode_components (b : ℝ) (z : ℂ) : decode b z = (b⁻¹*z.re,-z.im) := rfl

theorem decode_encode {b : ℝ} (hb : b ≠ 0) (x : Phase) : decode b (encode b x) = x := by
  rw [decode_components]
  change (b⁻¹*(b*x.1),-(-x.2)) = x
  simp [hb]

theorem encode_decode {b : ℝ} (hb : b ≠ 0) (z : ℂ) : encode b (decode b z) = z := by
  rw [decode_components]
  apply Complex.ext
  · change b*(b⁻¹*z.re) = z.re
    rw [← mul_assoc,mul_inv_cancel₀ hb,one_mul]
  · change -(-z.im) = z.im
    simp

private theorem encode_ne_zero {b : ℝ} {x : Phase} (hb : b ≠ 0) (hx : x ≠ 0) :
    encode b x ≠ 0 := by
  intro h
  apply hx
  rw [← decode_encode hb x,h,map_zero]

private def exponentArgument (m k : ℝ) : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((frequency m k : ℂ)*Complex.I)

def angularPhase (m k t : ℝ) : ℂ := Complex.exp (exponentArgument m k t)

theorem angularPhase_exact (m k t : ℝ) :
    angularPhase m k t = Complex.exp (((frequency m k*t : ℝ):ℂ)*Complex.I) := by
  unfold angularPhase
  congr 1
  change t • ((frequency m k : ℂ)*Complex.I) = _
  rw [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem angularPhase_zero (m k : ℝ) : angularPhase m k 0 = 1 := by
  rw [angularPhase,map_zero,Complex.exp_zero]

theorem angularPhase_add (m k s t : ℝ) :
    angularPhase m k (s+t) = angularPhase m k s * angularPhase m k t := by
  rw [angularPhase,map_add,Complex.exp_add]
  rfl

private theorem angularPhase_hasDerivAt (m k t : ℝ) :
    HasDerivAt (angularPhase m k)
      (angularPhase m k t * ((frequency m k : ℂ)*Complex.I)) t := by
  have h : HasDerivAt (exponentArgument m k : ℝ → ℂ)
      ((frequency m k : ℂ)*Complex.I) t := by
    have h := ((exponentArgument m k).hasFDerivAt (x := t)).hasDerivAt
    simpa [exponentArgument] using h
  exact h.cexp

/-- Usual actual oscillator energy at (q,p). -/
def energy (m k : ℝ) (x : Phase) : ℝ := x.2^2/(2*m)+k*x.1^2/2

def vectorField (m k : ℝ) (x : Phase) : Phase := (x.2/m,-k*x.1)

def energyDerivative (m k : ℝ) (x : Phase) : Phase →L[ℝ] ℝ :=
  (k*x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (x.2/m) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem energy_hasFDerivAt {m k : ℝ} (hm : 0 < m) (x : Phase) :
    HasFDerivAt (energy m k) (energyDerivative m k x) x := by
  have hp := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)).pow 2).const_mul (1/(2*m))
  have hq := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).pow 2).const_mul (k/2)
  have hf : (fun z : Phase ↦ (1/(2*m))*z.2^2+(k/2)*z.1^2) = energy m k := by
    funext z
    unfold energy
    ring
  have h := hp.add hq
  change HasFDerivAt (fun z : Phase ↦ (1/(2*m))*z.2^2+(k/2)*z.1^2) _ x at h
  rw [hf] at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  norm_num [energyDerivative,nsmul_eq_mul,smul_eq_mul]
  field_simp [hm.ne']
  ring

/-- Check the sign versus the actual standard dq∧dp evaluation. -/
theorem canonical_pair_hamilton (m k : ℝ) (x v : Phase) :
    (vectorField m k x).1*v.2 - v.1*(vectorField m k x).2 = energyDerivative m k x v := by
  change x.2/m*v.2 - v.1*(-k*x.1) = (k*x.1)*v.1+(x.2/m)*v.2
  ring

def flow (m k t : ℝ) (x : Phase) : Phase :=
  decode (springScale m k) (angularPhase m k t * encode (springScale m k) x)

theorem flow_encoded {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (t : ℝ) (x : Phase) :
    encode (springScale m k) (flow m k t x) =
      angularPhase m k t * encode (springScale m k) x :=
  encode_decode (springScale_pos hm hk).ne' _

theorem flow_zero {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (x : Phase) :
    flow m k 0 x = x := by
  rw [flow,angularPhase_zero,one_mul,decode_encode (springScale_pos hm hk).ne']

theorem flow_add {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (s t : ℝ) (x : Phase) :
    flow m k (s+t) x = flow m k s (flow m k t x) := by
  rw [flow,flow,angularPhase_add,flow_encoded hm hk,mul_assoc]

private theorem decode_fixed_generator {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (z : ℂ) :
    decode (springScale m k) (((frequency m k : ℂ)*Complex.I)*z) =
      vectorField m k (decode (springScale m k) z) := by
  rw [decode_components,decode_components]
  apply Prod.ext
  · change (springScale m k)⁻¹ * (((frequency m k : ℂ)*Complex.I)*z).re =
      -z.im / m
    rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_mul,sub_zero,mul_one,add_zero,zero_sub]
    dsimp [frequency]
    field_simp [(springScale_pos hm hk).ne',hm.ne']
  · change -(((frequency m k : ℂ)*Complex.I)*z).im =
      -k * ((springScale m k)⁻¹*z.re)
    rw [Complex.mul_im,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_mul,sub_zero,mul_one,add_zero,zero_add]
    rw [frequency_eq_div_scale hm hk]
    ring

/-- Actual real-time Hamilton ODE on the original phase plane, for
every start and every real time. No trigonometric derivative cache
is needed: the verified derivative of the actual complex exponential
is transported through the explicit real phase readout. -/
theorem flow_hasDerivAt {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (t : ℝ) (x : Phase) :
    HasDerivAt (fun s : ℝ ↦ flow m k s x) (vectorField m k (flow m k t x)) t := by
  let b := springScale m k
  let z := encode b x
  have h₁ := (angularPhase_hasDerivAt m k t).mul_const z
  have h₂ := ((decode b).hasFDerivAt (x := angularPhase m k t*z)).comp t h₁.hasFDerivAt
  have h₃ := h₂.hasDerivAt
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at h₃
  change HasDerivAt (fun s ↦ flow m k s x)
    (decode b ((angularPhase m k t * ((frequency m k : ℂ)*Complex.I))*z)) t at h₃
  refine h₃.congr_deriv ?_
  calc
    _ = decode b (((frequency m k : ℂ)*Complex.I)*(angularPhase m k t*z)) := by
      congr 1
      ring
    _ = _ := decode_fixed_generator hm hk (angularPhase m k t*z)

theorem angularPhase_normSq (m k t : ℝ) : Complex.normSq (angularPhase m k t) = 1 := by
  rw [← Complex.sq_norm,angularPhase_exact,Complex.norm_exp_ofReal_mul_I,one_pow]

/-- The oscillator's original energy is exactly the squared length of
its actual rescaled (q,p) coordinate divided by 2m. -/
theorem energy_encoded {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (x : Phase) :
    energy m k x = Complex.normSq (encode (springScale m k) x)/(2*m) := by
  rw [Complex.normSq_apply]
  change x.2^2/(2*m)+k*x.1^2/2 =
    ((springScale m k*x.1)*(springScale m k*x.1)+(-x.2)*(-x.2))/(2*m)
  have h : (springScale m k*x.1)*(springScale m k*x.1)+(-x.2)*(-x.2) =
      (m*k)*x.1^2+x.2^2 := by
    calc
      _ = springScale m k^2*x.1^2+x.2^2 := by ring
      _ = _ := by rw [springScale_sq hm hk]
  rw [h]
  field_simp [hm.ne']
  ring

theorem flow_preserves_energy {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (t : ℝ) (x : Phase) :
    energy m k (flow m k t x) = energy m k x := by
  rw [energy_encoded hm hk,energy_encoded hm hk,flow_encoded hm hk,Complex.normSq_mul,
    angularPhase_normSq,one_mul]

private theorem angularPhase_eq_one_iff (m k t : ℝ) :
    angularPhase m k t = 1 ↔ ∃ n : ℤ, (n:ℝ)*(2*Real.pi) = frequency m k*t := by
  rw [angularPhase_exact]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re,Complex.one_re] at hr
    exact (Real.cos_eq_one_iff _).mp hr
  · rintro ⟨n,hn⟩
    rw [← hn]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re,Real.cos_int_mul_two_pi,Complex.one_re]
    · rw [Complex.exp_ofReal_mul_I_im,Complex.one_im]
      apply Real.sin_eq_zero_iff.mpr
      refine ⟨n*2,?_⟩
      push_cast
      ring

/-- Only the zero equilibrium has every time as a return.
All nonzero actual phase points have exactly the integer period lattice. -/
theorem flow_return_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : Phase}
    (hx : x ≠ 0) (t : ℝ) : flow m k t x = x ↔
      ∃ n : ℤ, t = (n:ℝ)*period m k := by
  have hb := (springScale_pos hm hk).ne'
  have hf := (frequency_pos hm hk).ne'
  have hr : flow m k t x = x ↔ angularPhase m k t = 1 := by
    constructor
    · intro h
      have he := congrArg (encode (springScale m k)) h
      rw [flow_encoded hm hk] at he
      exact mul_right_cancel₀ (encode_ne_zero hb hx) (he.trans (one_mul _).symm)
    · intro h
      rw [flow,h,one_mul,decode_encode hb]
  rw [hr,angularPhase_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    calc
      t = ((n:ℝ)*(2*Real.pi))/frequency m k := (eq_div_iff hf).2 (by nlinarith only [hn])
      _ = (n:ℝ)*period m k := by rw [period,mul_div_assoc]
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [hn,period]
    field_simp [hf]

/-- The sharp strictly positive first return, not just a period. -/
theorem flow_first_positive_return {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x : Phase}
    (hx : x ≠ 0) :
    0 < period m k ∧ flow m k (period m k) x = x ∧
      ∀ t > 0, flow m k t x = x → period m k ≤ t := by
  have hp : 0 < period m k := div_pos (mul_pos (by norm_num) Real.pi_pos) (frequency_pos hm hk)
  refine ⟨hp,(flow_return_iff hm hk hx _).2 ⟨1,by simp⟩,?_⟩
  intro t ht he
  obtain ⟨n,rfl⟩ := (flow_return_iff hm hk hx t).mp he
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left ht hp.le
  have hni : 0 < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr hni)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hp.le

#print axioms energy_hasFDerivAt
#print axioms canonical_pair_hamilton
#print axioms flow_zero
#print axioms flow_add
#print axioms flow_hasDerivAt
#print axioms flow_preserves_energy
#print axioms flow_return_iff
#print axioms flow_first_positive_return
end CannasHarness.Chapter18ActualOscillatorFlow
