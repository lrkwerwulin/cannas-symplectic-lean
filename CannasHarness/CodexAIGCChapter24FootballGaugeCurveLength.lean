import CannasHarness.CodexAIGCChapter24FootballMetricAtlasLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set MeasureTheory Filter Topology
namespace CannasHarness.Smooth.Ch24Football
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)
open scoped Real

def footballAngularCurve (r t : ℝ) : ℂ := r • (Circle.exp t : ℂ)

theorem footballAngularCurve_deriv (r t : ℝ) :
    HasDerivAt (footballAngularCurve r) (Complex.I * footballAngularCurve r t) t := by
  let f : ℂ → ℂ := fun z => z * Complex.I
  have hf : HasDerivAt f Complex.I (t : ℂ) := by
    simpa [f] using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
  have h := ((Complex.hasDerivAt_exp (f t)).comp (t : ℂ) hf).comp_ofReal.const_smul r
  have hh : (r • (fun s : ℝ => Complex.exp (f s))) = footballAngularCurve r := by
    funext s
    rfl
  change HasDerivAt (r • (fun s : ℝ => Complex.exp (f s))) _ t at h
  rw [hh] at h
  convert h using 1
  change Complex.I * ((r : ℂ) * Complex.exp ((t : ℂ)*Complex.I)) =
    (r : ℂ) * (Complex.exp ((t : ℂ)*Complex.I) * Complex.I)
  ring

theorem footballAngularCurve_normSq (r t : ℝ) :
    Complex.normSq (footballAngularCurve r t) = r^2 := by
  change Complex.normSq ((r : ℂ) * (Circle.exp t : ℂ)) = _
  rw [map_mul, Circle.normSq_coe, mul_one, Complex.normSq_ofReal, pow_two]

def footballAngularOrbit (k l : ℕ) (C : ℝ) (hk : 0 < k) (r : ℝ)
    (hr : (l : ℝ) * r^2 < C) (t : ℝ) : FootballQ k l C :=
  footballNorthOrbitMap k l C hk ⟨footballAngularCurve r t, by
    change (l : ℝ) * Complex.normSq (footballAngularCurve r t) < C
    rwa [footballAngularCurve_normSq]⟩

theorem footballAngularOrbit_eq_iff (k l : ℕ) (C : ℝ) (hk : 0 < k) (hkl : k.Coprime l)
    (r : ℝ) (hr : (l : ℝ) * r^2 < C) (hr0 : 0 < r) (s t : ℝ) :
    footballAngularOrbit k l C hk r hr s = footballAngularOrbit k l C hk r hr t ↔
      ∃ m : ℤ, t-s = (m : ℝ) * (2 * π / (k : ℝ)) := by
  unfold footballAngularOrbit
  rw [footballNorthOrbitMap_fiber]
  have hz : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have H (g : circleRoots k) :
      footballGaugeRotate k l g (footballAngularCurve r s) = footballAngularCurve r t ↔
      g.val^l = Circle.exp (t-s) := by
    apply Iff.trans _ Circle.coe_injective.eq_iff
    rw [Circle.coe_pow]
    change (g.val : ℂ)^l * ((r : ℂ) * (Circle.exp s : ℂ)) =
      (r : ℂ) * (Circle.exp t : ℂ) ↔ _
    rw [show Circle.exp t = Circle.exp (t-s) * Circle.exp s by rw [← Circle.exp_add]; congr 1; ring,
      Circle.coe_mul]
    rw [mul_left_comm ((g.val : ℂ)^l), mul_right_inj' hz, mul_left_inj' (Circle.coe_ne_zero _)]
  simp only [H]
  have hp : (∃ g : circleRoots k, g.val^l = Circle.exp (t-s)) ↔ (Circle.exp (t-s))^k = 1 := by
    constructor
    · rintro ⟨g,hg⟩
      rw [← hg, ← pow_mul, mul_comm l k, pow_mul, g.property, one_pow]
    · intro h
      have hc : l.Coprime (orderOf (Circle.exp (t-s))) :=
        hkl.symm.of_dvd_right (orderOf_dvd_of_pow_eq_one h)
      obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
      refine ⟨⟨(Circle.exp (t-s))^m, ?_⟩, ?_⟩
      · change ((Circle.exp (t-s))^m)^k = 1
        rw [← pow_mul, mul_comm m k, pow_mul, h, one_pow]
      · rwa [← pow_mul, mul_comm m l, pow_mul]
  rw [hp, ← Circle.exp_nsmul, Circle.exp_eq_one]
  simp only [nsmul_eq_mul]
  apply exists_congr
  intro m
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← mul_div_assoc, eq_div_iff hkR, mul_comm (t-s)]

theorem footballAngularOrbit_leastPeriod (k l : ℕ) (C : ℝ) (hk : 0 < k) (hkl : k.Coprime l)
    (r : ℝ) (hr : (l : ℝ) * r^2 < C) (hr0 : 0 < r) (s : ℝ) :
    IsLeast {h : ℝ | 0 < h ∧
      footballAngularOrbit k l C hk r hr (s+h) = footballAngularOrbit k l C hk r hr s}
      (2 * π / (k : ℝ)) := by
  have hpos : 0 < 2 * π / (k : ℝ) := by positivity
  constructor
  · refine ⟨hpos, ((footballAngularOrbit_eq_iff k l C hk hkl r hr hr0 s _).mpr ⟨1,?_⟩).symm⟩
    ring
  · intro h hh
    obtain ⟨m,hm⟩ := (footballAngularOrbit_eq_iff k l C hk hkl r hr hr0 s _).mp hh.2.symm
    have he : h = (m : ℝ) * (2 * π / (k : ℝ)) := by linarith
    have hmpos : (0 : ℝ) < m := pos_of_mul_pos_left (he ▸ hh.1) hpos.le
    have him : (1 : ℤ) ≤ m := by exact_mod_cast hmpos
    rw [he]
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m by exact_mod_cast him) hpos.le

def footballGaugeRadialA (k l : ℕ) (C r : ℝ) : ℝ :=
  1 + (l : ℝ)^2 / ((k : ℝ) * (C-(l : ℝ) * r^2)) * r^2

def footballGaugeSpeed (k l : ℕ) (C : ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt (footballGaugeBilinear k l C (γ t) (deriv γ t) (deriv γ t))

def footballGaugeCurveLength (k l : ℕ) (C : ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, footballGaugeSpeed k l C γ t

private theorem angularMetricSq (k l : ℕ) (C r t : ℝ)
    (hk : 0 < k) (hr : (l : ℝ) * r^2 < C) :
    let w := footballAngularCurve r t
    footballGaugeBilinear k l C w (Complex.I * w) (Complex.I * w) =
      r^2 / footballGaugeRadialA k l C r := by
  let w := footballAngularCurve r t
  let ρ := footballGaugeRadius k l C w
  have hw : w ∈ footballGaugeDisk l C := by
    change (l : ℝ) * Complex.normSq w < C
    rwa [footballAngularCurve_normSq]
  have hρ := (footballGauge_on_level k l C w hk hw).1
  have hA := footballGauge_A_formula k l C w hk hw
  rw [footballAngularCurve_normSq] at hA
  have hp := footballHorizontal_polar k l ρ r (Circle.exp t) 0 1 hk hρ
  have hb := footballGaugeBilinear_horizontal k l C w (Complex.I*w) (Complex.I*w) hk hw
  change footballGaugeBilinear k l C w (Complex.I*w) (Complex.I*w) = _
  rw [hb]
  change realDot₂
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w (Complex.I*w)))
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w (Complex.I*w))) = _
  have H : footballA k l ρ w = footballGaugeRadialA k l C r := hA
  rw [← H]
  simpa only [zero_smul,zero_add,one_smul,zero_pow (by decide : 2 ≠ 0),mul_zero,one_pow,mul_one,
    w,footballAngularCurve,footballB,div_eq_mul_inv] using hp

theorem footballAngularCurve_speed (k l : ℕ) (C r t : ℝ)
    (hk : 0 < k) (hr : (l : ℝ) * r^2 < C) (hr0 : 0 ≤ r) :
    footballGaugeSpeed k l C (footballAngularCurve r) t =
      r / Real.sqrt (footballGaugeRadialA k l C r) := by
  unfold footballGaugeSpeed
  rw [(footballAngularCurve_deriv r t).deriv]
  rw [angularMetricSq k l C r t hk hr]
  rw [Real.sqrt_div (sq_nonneg r),Real.sqrt_sq hr0]

theorem footballAngularOrbit_oneTurn_length (k l : ℕ) (C r s : ℝ)
    (hk : 0 < k) (hr : (l : ℝ) * r^2 < C) (hr0 : 0 ≤ r) :
    footballGaugeCurveLength k l C (footballAngularCurve r) s (s + 2*π/(k:ℝ)) =
      (2*π/(k:ℝ)) * (r / Real.sqrt (footballGaugeRadialA k l C r)) := by
  unfold footballGaugeCurveLength
  simp_rw [footballAngularCurve_speed k l C r _ hk hr hr0]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  ring

def footballRadialCurve (t : ℝ) : ℂ := t

theorem footballRadialCurve_speed (k l : ℕ) (C t : ℝ)
    (hk : 0 < k) (ht : (l : ℝ) * t^2 < C) :
    footballGaugeSpeed k l C footballRadialCurve t = Real.sqrt (footballGaugeRadialA k l C t) := by
  have hd : HasDerivAt footballRadialCurve 1 t := by
    exact (hasDerivAt_id t).ofReal_comp
  let w := footballRadialCurve t
  let ρ := footballGaugeRadius k l C w
  have hn : Complex.normSq w = t^2 := by simp [w,footballRadialCurve,Complex.normSq_ofReal,pow_two]
  have hw : w ∈ footballGaugeDisk l C := by
    change (l : ℝ) * Complex.normSq w < C
    rwa [hn]
  have hρ := (footballGauge_on_level k l C w hk hw).1
  have hA := footballGauge_A_formula k l C w hk hw
  rw [hn] at hA
  have H : footballA k l ρ w = footballGaugeRadialA k l C t := hA
  have hp := footballHorizontal_polar k l ρ t (1 : Circle) 1 0 hk hρ
  have h : (t • ((1 : Circle) : ℂ)) = w := by simp [w,footballRadialCurve]
  dsimp only at hp
  rw [h] at hp
  unfold footballGaugeSpeed
  rw [hd.deriv]
  congr 1
  rw [footballGaugeBilinear_horizontal k l C w 1 1 hk hw]
  change realDot₂
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w 1))
    (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w 1)) = _
  simpa [H] using hp

theorem footballRadialCurve_length (k l : ℕ) (C r : ℝ)
    (hk : 0 < k) (hr : (l : ℝ) * r^2 < C) (hr0 : 0 ≤ r) :
    footballGaugeCurveLength k l C footballRadialCurve 0 r =
      ∫ t in (0:ℝ)..r, Real.sqrt (footballGaugeRadialA k l C t) := by
  unfold footballGaugeCurveLength
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr0] at ht
  apply footballRadialCurve_speed k l C t hk
  have he : t^2 ≤ r^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), mul_nonneg hr0 (sub_nonneg.mpr ht.2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (l : ℝ))).trans_lt hr

private theorem radialA_continuousAt_zero (k l : ℕ) (C : ℝ) (hk : 0 < k) (hC : 0 < C) :
    ContinuousAt (footballGaugeRadialA k l C) 0 := by
  have hden : Continuous (fun r : ℝ => (k : ℝ) * (C-(l : ℝ)*r^2)) := by fun_prop
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (k : ℝ) * (C-(l : ℝ)*(0:ℝ)^2) ≠ 0 := by
    simpa using (mul_pos hkR hC).ne'
  exact continuousAt_const.add
    ((continuousAt_const.div hden.continuousAt hd0).mul (continuousAt_id.pow 2))

private theorem radialA_zero (k l : ℕ) (C : ℝ) : footballGaugeRadialA k l C 0 = 1 := by
  simp [footballGaugeRadialA]

/-- Comparison with the length of the actual straight radial gauge curve;
this does not identify that curve's length with an intrinsic distance. -/
theorem footballGauge_circumference_radialLength_limit (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hC : 0 < C) :
    Tendsto
      (fun r : ℝ => footballGaugeCurveLength k l C (footballAngularCurve r) 0 (2*π/(k:ℝ)) /
        footballGaugeCurveLength k l C footballRadialCurve 0 r)
      (𝓝[>] 0) (𝓝 (2*π/(k:ℝ))) := by
  let F : ℝ → ℝ := fun t => Real.sqrt (footballGaugeRadialA k l C t)
  let L : ℝ → ℝ := fun r => ∫ t in (0:ℝ)..r, F t
  have hcF : ContinuousAt F 0 := Real.continuous_sqrt.continuousAt.comp (radialA_continuousAt_zero k l C hk hC)
  have hf0 : F 0 = 1 := by simp [F,radialA_zero]
  have hmeas : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F footballGaugeRadialA
    fun_prop
  have hd : HasDerivAt L 1 0 := by
    rw [← hf0]
    exact intervalIntegral.integral_hasDerivAt_right (by simp) hmeas.stronglyMeasurableAtFilter hcF
  have hdlim : Tendsto (fun r : ℝ => L r / r) (𝓝[>] 0) (𝓝 1) := by
    simpa [L,smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero_right
  have hs : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    rw [← hf0]
    exact hcF.continuousWithinAt
  have hh := ((tendsto_const_nhds (x := 2*π/(k:ℝ))).div hs one_ne_zero).div hdlim one_ne_zero
  simp only [div_one] at hh
  refine hh.congr' ?_
  have hOpen : IsOpen {r : ℝ | (l : ℝ)*r^2 < C} :=
    isOpen_lt (by fun_prop) continuous_const
  have h0 : (0:ℝ) ∈ {r : ℝ | (l : ℝ)*r^2 < C} := by simpa using hC
  have hgood : ∀ᶠ r : ℝ in 𝓝[>] 0, (l : ℝ)*r^2 < C :=
    nhdsWithin_le_nhds (hOpen.mem_nhds h0)
  filter_upwards [hgood,self_mem_nhdsWithin] with r hr hr0
  have hp : 0 < r := hr0
  rw [show 2*π/(k:ℝ) = 0+2*π/(k:ℝ) by ring,
    footballAngularOrbit_oneTurn_length k l C r 0 hk hr hp.le,
    footballRadialCurve_length k l C r hk hr hp.le]
  simp only [zero_add,Pi.div_apply]
  change ((2*π/(k:ℝ))/F r)/(L r/r) = ((2*π/(k:ℝ))*(r/F r))/L r
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

#print axioms footballAngularCurve_deriv
#print axioms footballAngularCurve_normSq
#print axioms footballAngularOrbit_eq_iff
#print axioms footballAngularOrbit_leastPeriod
#print axioms footballAngularCurve_speed
#print axioms footballAngularOrbit_oneTurn_length
#print axioms footballRadialCurve_speed
#print axioms footballRadialCurve_length
#print axioms footballGauge_circumference_radialLength_limit
end CannasHarness.Smooth.Ch24Football
