import CannasHarness.Chapter18PendulumLibrationTopology

/-! Exact projected angular range of the genuine low-energy native circle.
The corrected width formula and cutoff are intentionally NOT called the
literal printed HW13(b) width<π assertion. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumAngularWidth
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability Ch18PendulumNativeCritical
open Ch18PendulumLibration

def principalAngle (p : P) : ℝ := Complex.arg (p.proj:ℂ)
def amplitude (h : ℝ) : ℝ := 2*Real.arcsin (radius h)
def angularWidth (h : ℝ) : ℝ := 4*Real.arcsin (radius h)

theorem principalAngle_lowParam {h : ℝ} (h0 : 0<h) (h2 : h<2) (u : Circle) :
    principalAngle (lowParam h u)=lowAngle h u := by
  change Complex.arg (Circle.exp (lowAngle h u):ℂ)=lowAngle h u
  exact Circle.arg_exp (lowAngle_mem h0 h2 u).1 (lowAngle_mem h0 h2 u).2.le

theorem lowAngle_bounds {h : ℝ} (h0 : 0<h) (h2 : h<2) (u : Circle) :
    lowAngle h u ∈ Icc (-amplitude h) (amplitude h) := by
  have hr : 0<radius h := (radius_properties h0 h2).1
  obtain ⟨hl,hu⟩ := circle_re_bounds u
  have hleft := Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_left hl hr.le)
  have hright := Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_left hu hr.le)
  simp only [mul_neg_one,mul_one,Real.arcsin_neg] at hleft hright
  unfold lowAngle amplitude
  constructor <;> linarith

theorem range_lowAngle {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    range (lowAngle h)=Icc (-amplitude h) (amplitude h) := by
  apply Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact lowAngle_bounds h0 h2 u
  · apply (isPreconnected_range (lowAngle_continuous h)).Icc_subset
    · refine ⟨(-1 : Circle),?_⟩
      change 2*Real.arcsin (radius h*(-1))=-(2*Real.arcsin (radius h))
      rw [mul_neg_one,Real.arcsin_neg]
      ring
    · refine ⟨(1 : Circle),?_⟩
      change 2*Real.arcsin (radius h*1)=2*Real.arcsin (radius h)
      rw [mul_one]

/-- Exact image, with both endpoints attained, of the actual native level
under the principal angle. Continuity of arg across its cut is not assumed. -/
theorem native_projected_angular_range {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    principalAngle '' nativeLevel h=Icc (-amplitude h) (amplitude h) := by
  rw [←range_lowParam h0 h2,←Set.range_comp]
  have heq : (principalAngle ∘ lowParam h)=lowAngle h :=
    funext (principalAngle_lowParam h0 h2)
  rw [heq,range_lowAngle h0 h2]

theorem exact_projected_width (h : ℝ) :
    amplitude h-(-amplitude h)=angularWidth h := by
  unfold amplitude angularWidth
  ring

theorem corrected_width_bounds {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    0<angularWidth h ∧ angularWidth h<2*Real.pi := by
  obtain ⟨hr,hr1,_⟩ := radius_properties h0 h2
  have hl := Real.arcsin_pos.mpr hr
  have hu := Real.arcsin_lt_pi_div_two.mpr hr1
  unfold angularWidth
  constructor <;> linarith

/-- Sharp energy cutoff for the printed π-width: the inequality is true
exactly below energy1, NOT throughout the libration regime 0<h<2. -/
theorem corrected_width_lt_pi_iff {h : ℝ} (h0 : 0<h) (h2 : h<2) :
    angularWidth h<Real.pi ↔ h<1 := by
  obtain ⟨hr,hr1,hrsq⟩ := radius_properties h0 h2
  have hsin : Real.arcsin (radius h)<Real.pi/4 ↔
      radius h<Real.sin (Real.pi/4) :=
    Real.arcsin_lt_iff_lt_sin ⟨by linarith,hr1.le⟩
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hsqrt : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have hsnonneg : 0≤Real.sqrt 2/2 := by positivity
  constructor
  · intro hw
    have ha : Real.arcsin (radius h)<Real.pi/4 := by unfold angularWidth at hw;linarith
    have hc : radius h<Real.sqrt 2/2 := by
      simpa only [Real.sin_pi_div_four] using hsin.mp ha
    have hsq := (sq_lt_sq₀ hr.le hsnonneg).mpr hc
    nlinarith
  · intro hh
    have hsq : radius h^2<(Real.sqrt 2/2)^2 := by nlinarith
    have hc : radius h<Real.sqrt 2/2 := (sq_lt_sq₀ hr.le hsnonneg).mp hsq
    have ha : Real.arcsin (radius h)<Real.pi/4 :=
      hsin.mpr (by simpa only [Real.sin_pi_div_four] using hc)
    unfold angularWidth
    linarith

theorem width_at_one : angularWidth 1=Real.pi := by
  have hr := radius_properties (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<2)
  have hsqrt : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have heq : radius 1=Real.sqrt 2/2 :=
    (sq_eq_sq₀ hr.1.le (by positivity)).mp (by nlinarith [hr.2.2])
  unfold angularWidth
  rw [heq,←Real.sin_pi_div_four,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

theorem angularWidth_continuous : Continuous angularWidth :=
  (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_id.div_const 2))).const_mul 4

theorem width_at_two : angularWidth 2=2*Real.pi := by
  norm_num [angularWidth,radius,Real.arcsin_one]
  ring

/-- The corrected uniform bound2π is genuinely sharp over all low energies. -/
theorem corrected_uniform_bound_sharp (B : ℝ) (hB : B<2*Real.pi) :
    ∃ h : ℝ,0<h ∧ h<2 ∧ B<angularWidth h := by
  have ht := angularWidth_continuous.continuousAt (x := (2 : ℝ))
  have hT := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (2 : ℝ)))
  rw [width_at_two] at hT
  have hb : ∀ᶠ h in 𝓝[<] (2 : ℝ),B<angularWidth h :=
    hT.eventually (eventually_gt_nhds hB)
  have hp : ∀ᶠ h in 𝓝[<] (2 : ℝ),0<h :=
    (eventually_gt_nhds (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ h in 𝓝[<] (2 : ℝ),h<2 := self_mem_nhdsWithin
  obtain ⟨h,hbh,hph,hlh⟩ := (hb.and (hp.and hl)).exists
  exact ⟨h,hph,hlh,hbh⟩

#print axioms native_projected_angular_range
#print axioms exact_projected_width
#print axioms corrected_width_bounds
#print axioms corrected_width_lt_pi_iff
#print axioms width_at_one
#print axioms corrected_uniform_bound_sharp
end CannasHarness.Smooth.Ch18PendulumAngularWidth
