import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open MeasureTheory Filter Set
open scoped Interval Topology

namespace CannasHarness.NativeDelzant

/-- A short nonzero integral exists by continuity and the real part at zero. -/
theorem continuous_character_shortIntegral_ne_zero
    (h : ℝ → ℂ) (hc : Continuous h) (h0 : h 0 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ (∫ x in (0 : ℝ)..ε, h x) ≠ 0 := by
  have hrc : Continuous (fun x => (h x).re) := Complex.continuous_re.comp hc
  have h0r : (h 0).re = 1 := by rw [h0]; rfl
  have hn : ∀ᶠ x in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < (h x).re := by
    have ht : (1 / 2 : ℝ) < (h 0).re := by rw [h0r]; norm_num
    exact (isOpen_Ioi.preimage hrc).mem_nhds ht
  rcases Metric.mem_nhds_iff.mp hn with ⟨r,hr,hs⟩
  let ε : ℝ := r / 2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) ε) : (1 / 2 : ℝ) ≤ (h x).re := by
    apply le_of_lt
    apply hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (by dsimp [ε]; linarith)
  have hle : (∫ x in (0 : ℝ)..ε, (1 / 2 : ℝ)) ≤ ∫ x in (0 : ℝ)..ε, (h x).re :=
    intervalIntegral.integral_mono_on he.le (continuous_const.intervalIntegrable _ _)
       (hrc.intervalIntegrable _ _) hh
  have hp : 0 < ∫ x in (0 : ℝ)..ε, (h x).re := by
    calc
      0 < ε * (1 / 2 : ℝ) := by positivity
      _ = ∫ x in (0 : ℝ)..ε, (1 / 2 : ℝ) := by simp [intervalIntegral.integral_const]
      _ ≤ _ := hle
  refine ⟨ε, he, ?_⟩
  intro hz
  have hrz := congrArg Complex.re hz
  change RCLike.re (∫ x in (0 : ℝ)..ε, h x) = RCLike.re (0 : ℂ) at hrz
  rw [← intervalIntegral.intervalIntegral_re (hc.intervalIntegrable _ _)] at hrz
  exact hp.ne' (hrz.trans RCLike.zero_re)

/-- The real lift of a continuous multiplicative character with period 1
has an integral exponential weight. -/
theorem continuous_periodOneCharacter_integerWeight
    (h : ℝ → ℂ) (hc : Continuous h)
    (h0 : h 0 = 1) (h1 : h 1 = 1)
    (hm : ∀ x y : ℝ, h (x+y) = h x * h y) :
    ∃ n : ℤ, ∀ t : ℝ, h t = Complex.exp ((t : ℂ) * (n : ℂ) * (2 * Real.pi * Complex.I)) := by
  obtain ⟨ε, _, hε⟩ := continuous_character_shortIntegral_ne_zero h hc h0
  let C : ℂ := ∫ x in (0 : ℝ)..ε, h x
  let A : ℝ → ℂ := fun t => ∫ x in (0 : ℝ)..t, h x
  let c : ℂ := (h ε - 1) / C
  have hC : C ≠ 0 := hε
  have htrans (t : ℝ) : h t * C = A (t+ε) - A t := by
    calc
      _ = ∫ x in (0 : ℝ)..ε, h t * h x :=
        (intervalIntegral.integral_const_mul (h t) h).symm
      _ = ∫ x in (0 : ℝ)..ε, h (x+t) := by
        apply intervalIntegral.integral_congr
        intro x _
        change h t * h x = h (x+t)
        rw [add_comm x t, hm]
      _ = ∫ x in t..t+ε, h x := by
        simpa only [zero_add, add_comm ε t] using intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := ε) h t
      _ = _ := by
        change (∫ x in t..t+ε, h x) = (∫ x in (0 : ℝ)..t+ε, h x) - ∫ x in (0 : ℝ)..t, h x
        have hs := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 t)
          (hc.intervalIntegrable t (t+ε))
        apply eq_sub_of_add_eq
        simpa only [add_comm] using hs
  have hA (t : ℝ) : HasDerivAt A (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hform : h = fun t => (A (t+ε) - A t) / C := by
    funext t
    rw [← htrans, mul_div_cancel_right₀ _ hC]
  have hd (t : ℝ) : HasDerivAt h (c * h t) t := by
    have hshift : HasDerivAt (fun q : ℝ => q+ε) 1 t := (hasDerivAt_id t).add_const ε
    have hAsh : HasDerivAt (fun q => A (q+ε)) (h (t+ε)) t := by
      have hh := (hA (t+ε)).scomp t hshift
      change HasDerivAt (fun q => A (q+ε)) ((1 : ℝ) • h (t+ε)) t at hh
      rw [one_smul] at hh
      exact hh
    have hh : HasDerivAt h ((h (t+ε) - h t) / C) t := by
      have hh : HasDerivAt (fun q => (A (q+ε) - A q) / C) ((h (t+ε) - h t) / C) t :=
        (hAsh.sub (hA t)).div_const C
      rw [← hform] at hh
      exact hh
    convert hh using 1
    simp only [hm, c, div_eq_mul_inv]
    ring
  have hcancel (t : ℝ) :
      HasDerivAt (fun v : ℝ => h v * Complex.exp ((v : ℂ) * (-c))) 0 t := by
    have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t :=
      (hasDerivAt_id t).ofReal_comp
    have hexp := (hcast.mul_const (-c)).cexp
    convert (hd t).mul hexp using 1
    all_goals first | rfl | ring
  have heq (t : ℝ) : h t = Complex.exp ((t : ℂ) * c) := by
    have hh := is_const_of_deriv_eq_zero (fun q => (hcancel q).differentiableAt)
      (fun q => (hcancel q).deriv) t 0
    have hh' : h t * Complex.exp ((t : ℂ) * (-c)) = 1 := by
      simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, h0] using hh
    rw [mul_neg, Complex.exp_neg] at hh'
    exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp hh' |>.trans (one_mul _)
  have hperiod : Complex.exp c = 1 := by
    have he := heq 1
    simpa only [Complex.ofReal_one, one_mul, h1] using he.symm
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hperiod
  exact ⟨n, fun t => by rw [heq, hn]; congr 1; ring⟩

end CannasHarness.NativeDelzant
