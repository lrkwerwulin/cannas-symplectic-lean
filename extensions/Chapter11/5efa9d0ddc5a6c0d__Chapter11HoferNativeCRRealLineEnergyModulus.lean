import CannasHarness.Chapter11HoferNativeCRInteriorUniformMollification

/-! One-dimensional energy estimates with true Lebesgue interval
integrals. The factor 2 comes from the norm-square of a sum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14200000
set_option synthInstance.maxHeartbeats 850000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

private theorem native_hofer_CR_interval_volume_real (a b : ℝ) (hab : a≤b) :
    ((volume : Measure ℝ).restrict (Ioc a b)).real univ=b-a := by
  simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem native_hofer_CR_interval_integral_cauchy_square
    (g : ℝ→W) (hg : Continuous g) (a b : ℝ) (hab : a≤b) :
    ‖∫ x in Ioc a b,g x‖^2≤(b-a)*(∫ x in Ioc a b,‖g x‖^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hi : Integrable (fun x=>‖g x‖) μ :=
    (hg.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi₂ : Integrable (fun x=>‖g x‖^2) μ :=
    ((hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := native_hofer_CR_weighted_scalar_integral_square_le μ (fun x=>‖g x‖) (fun _=>1)
    (fun _=>zero_le_one) (integrable_const 1) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hi₂)
  simp only [one_mul] at h
  have hMass : (∫ x,(1:ℝ) ∂μ)=b-a := by
    rw [integral_const,smul_eq_mul,mul_one]
    exact native_hofer_CR_interval_volume_real a b hab
  rw [hMass] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans h

theorem native_hofer_CR_real_line_difference_energy
    (u g : ℝ→W) (hg : Continuous g) (hd : ∀ x,HasDerivAt u (g x) x)
    (a b x y : ℝ) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    ‖u x-u y‖^2≤ |x-y| *(∫ t in Ioc a b,‖g t‖^2) := by
  have hOrd (s t : ℝ) (hs : s∈Icc a b) (ht : t∈Icc a b) (hst : s≤t) :
      ‖u t-u s‖^2≤(t-s)*(∫ l in Ioc a b,‖g l‖^2) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=u)
      (a:=s) (b:=t) (fun z _=>hd z) (hg.intervalIntegrable s t)
    rw [intervalIntegral.integral_of_le hst] at hFTC
    rw [←hFTC]
    refine (native_hofer_CR_interval_integral_cauchy_square g hg s t hst).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hst)
    apply setIntegral_mono_set ((hg.norm.pow 2).continuousOn.integrableOn_compact
      (μ:=(volume : Measure ℝ)) (isCompact_Icc (a:=a) (b:=b)) |>.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ (fun _=>sq_nonneg _))
    exact ae_of_all _ (fun _ hz=>⟨hs.1.trans_lt hz.1,hz.2.trans ht.2⟩)
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,norm_sub_rev]
    exact hOrd x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hOrd y x hy hx hyx

theorem native_hofer_CR_real_line_point_energy
    (u g : ℝ→W) (hu : Continuous u) (hg : Continuous g) (hd : ∀ x,HasDerivAt u (g x) x)
    (a b x : ℝ) (hab : a<b) (hx : x∈Icc a b) :
    ‖u x‖^2≤(2/(b-a))*(∫ t in Ioc a b,‖u t‖^2)+2*(b-a)*(∫ t in Ioc a b,‖g t‖^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let E := ∫ t,‖g t‖^2 ∂μ
  let A := ∫ t,‖u t‖^2 ∂μ
  let L := b-a
  have hL : 0<L := sub_pos.mpr hab
  have hE : 0≤E := integral_nonneg (fun _=>sq_nonneg _)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hℓ (y : ℝ) (hy : y∈Ioc a b) : ‖u x‖^2≤2*‖u y‖^2+2*L*E := by
    have hy' := Ioc_subset_Icc_self hy
    have hD := native_hofer_CR_real_line_difference_energy u g hg hd a b x y hx hy'
    have hAbs : |x-y|≤L := by
      apply abs_le.mpr
      exact ⟨by dsimp [L]; linarith [hx.1,hy'.2],by dsimp [L]; linarith [hx.2,hy'.1]⟩
    have hDE : ‖u x-u y‖^2≤L*E := hD.trans (mul_le_mul_of_nonneg_right hAbs hE)
    have hN : ‖u x‖≤‖u x-u y‖+‖u y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u x-u y) (u y)
    have hP := pow_le_pow_left₀ (norm_nonneg _) hN 2
    nlinarith [sq_nonneg (‖u x-u y‖-‖u y‖)]
  have hA : Integrable (fun y=>‖u y‖^2) μ :=
    ((hu.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hDst : (∫ _ : ℝ,‖u x‖^2 ∂μ)≤∫ y,2*‖u y‖^2+2*L*E ∂μ := by
    apply integral_mono_ae (integrable_const _) ((hA.const_mul 2).add (integrable_const _))
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc (a:=a) (b:=b))] with y hy
    exact hℓ y hy
  have hMass : μ.real univ=L := native_hofer_CR_interval_volume_real a b hab.le
  rw [integral_const,smul_eq_mul,
    integral_add (hA.const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul,hMass] at hDst
  change ‖u x‖^2≤(2/L)*A+2*L*E
  calc
    _≤(2*A+L*(2*L*E))/L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm (‖u x‖^2) L] using hDst)
    _=_ := by field_simp

#print axioms native_hofer_CR_real_line_difference_energy
#print axioms native_hofer_CR_real_line_point_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
