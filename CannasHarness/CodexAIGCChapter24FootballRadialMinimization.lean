import CannasHarness.CodexAIGCChapter24FootballGaugeCurveLength
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set MeasureTheory Filter Topology
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)
namespace CannasHarness.Smooth.Ch24Football

private theorem norm_hasDeriv (w : ℝ → ℂ) (t : ℝ) (v : ℂ) (hd : HasDerivAt w v t)
    (hn : w t ≠ 0) : HasDerivAt (fun s => ‖w s‖) (realDot (w t) v / ‖w t‖) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have h : HasDerivAt (fun s => Complex.normSq (w s)) (2*realDot (w t) v) t := by
    have hfn : (⇑Complex.reCLM ∘ w * (⇑Complex.reCLM ∘ w) +
        ⇑Complex.imCLM ∘ w * (⇑Complex.imCLM ∘ w)) = fun s => Complex.normSq (w s) := by
      funext s
      rfl
    rw [← hfn]
    have hv' := (hre.mul hre).add (him.mul him)
    have he : Complex.reCLM v * (⇑Complex.reCLM ∘ w) t +
        (⇑Complex.reCLM ∘ w) t * Complex.reCLM v +
        (Complex.imCLM v * (⇑Complex.imCLM ∘ w) t +
        (⇑Complex.imCLM ∘ w) t * Complex.imCLM v) = 2 * realDot (w t) v := by
      simp [realDot]
      ring
    rw [he] at hv'
    exact hv'
  have h' := h.sqrt (Complex.normSq_pos.mpr hn).ne'
  have hsq (s : ℝ) : Real.sqrt (Complex.normSq (w s)) = ‖w s‖ := by
    rw [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hsq] at h'
  convert h' using 1
  ring

theorem footballGauge_radialComponent_sq_le (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    footballGaugeRadialA k l C ‖w‖ * (realDot w u / ‖w‖)^2 ≤ footballGaugeBilinear k l C w u u := by
  let ρ := footballGaugeRadius k l C w
  let D := realDot w u / ‖w‖
  let A := footballA k l ρ w
  let B := footballB k l ρ w
  let coef : ℝ := (l : ℝ)^2 / ((k : ℝ)^2*ρ^2)
  have hp := footballA_positive k l ρ w
  have hbp : 0 ≤ B := inv_nonneg.mpr hp.le
  have hr := norm_pos_iff.mpr hn
  have hdr : D * ‖w‖ = realDot w u := div_mul_cancel₀ _ hr.ne'
  have hh : (realDot w u)^2 + (realDot (Complex.I*w) u)^2 =
      ‖w‖^2 * Complex.normSq u := by
    rw [Complex.sq_norm]
    simp [realDot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  have hDu : D^2 ≤ Complex.normSq u := by
    have H : D^2 * ‖w‖^2 + (realDot (Complex.I*w) u)^2 = ‖w‖^2 * Complex.normSq u := by
      rw [← mul_pow,hdr]
      exact hh
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    nlinarith [sq_nonneg (realDot (Complex.I*w) u)]
  have ha : A = footballGaugeRadialA k l C ‖w‖ := by
    unfold A ρ footballGaugeRadialA
    rw [footballGauge_A_formula k l C w hk hw, Complex.normSq_eq_norm_sq]
  have H : coef * ‖w‖^2 = A - 1 := by
    unfold A footballA coef
    rw [Complex.sq_norm]
    ring
  have hAB : B + (A-1)*(1+B) = A := by
    change A⁻¹ + (A-1)*(1+A⁻¹) = A
    have hne : A ≠ 0 := hp.ne'
    calc
      _ = A - 1 + A * A⁻¹ := by ring
      _ = _ := by rw [mul_inv_cancel₀ hne]; ring
  have hd : realDot u u = Complex.normSq u := rfl
  change footballGaugeRadialA k l C ‖w‖ * D^2 ≤
    B * realDot u u + coef * (1+B) * realDot w u * realDot w u
  rw [← ha,hd,← hdr]
  calc
    A * D^2 = B * D^2 + coef * (1+B) * (D*‖w‖) * (D*‖w‖) := by
      calc
        _ = (B+(A-1)*(1+B))*D^2 := by rw [hAB]
        _ = _ := by rw [← H]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hDu hbp) le_rfl

theorem footballGauge_speed_ge_radial (k l : ℕ) (C : ℝ) (w : ℝ → ℂ) (t : ℝ)
    (hk : 0 < k) (hw : w t ∈ footballGaugeDisk l C) (hn : w t ≠ 0)
    (hd : DifferentiableAt ℝ w t) :
    Real.sqrt (footballGaugeRadialA k l C ‖w t‖) * |deriv (fun s => ‖w s‖) t| ≤
      footballGaugeSpeed k l C w t := by
  unfold footballGaugeSpeed
  rw [(norm_hasDeriv w t (deriv w t) hd.hasDerivAt hn).deriv]
  have h := Real.sqrt_le_sqrt (footballGauge_radialComponent_sq_le k l C (w t) (deriv w t) hk hw hn)
  have hA : 0 ≤ footballGaugeRadialA k l C ‖w t‖ := by
    have H : footballA k l (footballGaugeRadius k l C (w t)) (w t) =
        footballGaugeRadialA k l C ‖w t‖ := by
      rw [footballGauge_A_formula k l C _ hk hw, Complex.normSq_eq_norm_sq]
      rfl
    rw [← H]
    exact (footballA_positive k l _ _).le
  rw [Real.sqrt_mul hA, Real.sqrt_sq_eq_abs] at h
  exact h

def footballRadialPrimitive (k l : ℕ) (C r : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..r, Real.sqrt (footballGaugeRadialA k l C t)

private theorem radialF_continuousOn (k l : ℕ) (C : ℝ) (hk : 0 < k) :
    ContinuousOn (fun r : ℝ => Real.sqrt (footballGaugeRadialA k l C r))
      {r | (l : ℝ)*r^2 < C} := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  intro r hr
  have hden : Continuous (fun t : ℝ => (k : ℝ)*(C-(l:ℝ)*t^2)) := by fun_prop
  have hne : (k : ℝ)*(C-(l:ℝ)*r^2) ≠ 0 :=
    (mul_pos hkR (sub_pos.mpr hr)).ne'
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_const.add
      ((continuousWithinAt_const.div (hden.continuousAt.continuousWithinAt) hne).mul
        (continuousWithinAt_id.pow 2)))

private theorem radialPrimitive_hasDeriv (k l : ℕ) (C r : ℝ) (hk : 0 < k)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 ≤ r) :
    HasDerivAt (footballRadialPrimitive k l C) (Real.sqrt (footballGaugeRadialA k l C r)) r := by
  let F := fun t => Real.sqrt (footballGaugeRadialA k l C t)
  have hco := radialF_continuousOn k l C hk
  have hopen : IsOpen {t : ℝ | (l : ℝ)*t^2 < C} := isOpen_lt (by fun_prop) continuous_const
  have hcon := (hco r hr).continuousAt (hopen.mem_nhds hr)
  have hmeas : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F footballGaugeRadialA
    fun_prop
  have hsub : uIcc 0 r ⊆ {t : ℝ | (l : ℝ)*t^2 < C} := by
    rw [uIcc_of_le hr0]
    intro t ht
    have H : t^2 ≤ r^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),mul_nonneg hr0 (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (l:ℝ))).trans_lt hr
  exact intervalIntegral.integral_hasDerivAt_right
    ((hco.mono hsub).intervalIntegrable) hmeas.stronglyMeasurableAtFilter hcon

private theorem gaugeSpeed_continuousOn (k l : ℕ) (C : ℝ) (w : ℝ → ℂ)
    (hk : 0 < k) (hd : ContDiff ℝ 1 w) {S : Set ℝ}
    (hw : MapsTo w S (footballGaugeDisk l C)) :
    ContinuousOn (footballGaugeSpeed k l C w) S := by
  have hρ : Continuous (fun t => footballGaugeRadius k l C (w t)) := by
    unfold footballGaugeRadius
    exact (((continuous_const.sub (continuous_const.mul (Complex.continuous_normSq.comp hd.continuous))).div_const _).sqrt)
  have hρp (t : ℝ) (ht : t ∈ S) : 0 < footballGaugeRadius k l C (w t) :=
    (footballGauge_on_level k l C (w t) hk (hw ht)).1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  let co := fun t => (l : ℝ)^2 / ((k : ℝ)^2*(footballGaugeRadius k l C (w t))^2)
  have hco : ContinuousOn co S := continuousOn_const.div
    (continuousOn_const.mul (hρ.continuousOn.pow 2)) (fun t ht =>
      mul_ne_zero (pow_ne_zero _ hkR.ne') (pow_ne_zero _ (hρp t ht).ne'))
  have ha : ContinuousOn (fun t => footballA k l (footballGaugeRadius k l C (w t)) (w t)) S :=
    continuousOn_const.add (hco.mul ((Complex.continuous_normSq.comp hd.continuous).continuousOn))
  have hb : ContinuousOn (fun t => footballB k l (footballGaugeRadius k l C (w t)) (w t)) S :=
    ha.inv₀ (fun t _ => (footballA_positive k l _ _).ne')
  have hdot {p q : ℝ → ℂ} (hp : Continuous p) (hq : Continuous q) :
      Continuous (fun t => realDot (p t) (q t)) :=
    ((Complex.continuous_re.comp hp).mul (Complex.continuous_re.comp hq)).add
      ((Complex.continuous_im.comp hp).mul (Complex.continuous_im.comp hq))
  have hv := hd.continuous_deriv_one
  exact ((hb.mul (hdot hv hv).continuousOn).add
    ((((hco.mul (continuousOn_const.add hb)).mul (hdot hd.continuous hv).continuousOn)).mul
      (hdot hd.continuous hv).continuousOn)).sqrt

/-- Length controls the change of radial primitive on any interval lying
in the punctured gauge disk. -/
theorem footballGauge_radialPrimitive_sub_le (k l : ℕ) (C a b : ℝ) (w : ℝ → ℂ)
    (hk : 0 < k) (hab : a ≤ b) (hd : ContDiff ℝ 1 w)
    (hw : MapsTo w (Icc a b) (footballGaugeDisk l C)) (hn : ∀ t ∈ Icc a b, w t ≠ 0) :
    footballRadialPrimitive k l C ‖w b‖ - footballRadialPrimitive k l C ‖w a‖ ≤
      footballGaugeCurveLength k l C w a b := by
  let F := fun t => Real.sqrt (footballGaugeRadialA k l C t)
  let v := fun t => F ‖w t‖ * (realDot (w t) (deriv w t) / ‖w t‖)
  have hdom (t : ℝ) (ht : t ∈ Icc a b) : (l : ℝ)*‖w t‖^2 < C := by
    rw [Complex.sq_norm]
    exact hw ht
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => footballRadialPrimitive k l C ‖w s‖) (v t) t := by
    have H := (radialPrimitive_hasDeriv k l C _ hk (hdom t ht) (norm_nonneg _)).comp t
      (norm_hasDeriv w t (deriv w t) ((hd.differentiable (by decide)) t).hasDerivAt (hn t ht))
    exact H
  have hcontF : ContinuousOn (fun t => F ‖w t‖) (Icc a b) :=
    (radialF_continuousOn k l C hk).comp hd.continuous.norm.continuousOn hdom
  have hdot : Continuous (fun t => realDot (w t) (deriv w t)) :=
    ((Complex.continuous_re.comp hd.continuous).mul (Complex.continuous_re.comp hd.continuous_deriv_one)).add
      ((Complex.continuous_im.comp hd.continuous).mul (Complex.continuous_im.comp hd.continuous_deriv_one))
  have hcont : ContinuousOn v (Icc a b) := hcontF.mul
    (hdot.continuousOn.div hd.continuous.norm.continuousOn (fun t ht => (norm_pos_iff.mpr (hn t ht)).ne'))
  have hint : IntervalIntegrable v volume a b :=
    (uIcc_of_le hab ▸ hcont).intervalIntegrable
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => footballRadialPrimitive k l C ‖w s‖)
    (fun x hx => hder x ((uIcc_of_le hab) ▸ hx)) hint
  rw [← H]
  unfold footballGaugeCurveLength
  apply intervalIntegral.integral_mono_on hab hint
    (by
      have H := gaugeSpeed_continuousOn k l C w hk hd hw
      rw [← uIcc_of_le hab] at H
      exact H.intervalIntegrable)
  intro t ht
  have hD := (hd.differentiable (by decide)) t
  have hb := footballGauge_speed_ge_radial k l C w t hk (hw ht) (hn t ht) hD
  rw [(norm_hasDeriv w t (deriv w t) hD.hasDerivAt (hn t ht)).deriv] at hb
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans hb

/-- The straight radial length is a lower bound for every genuine C¹ lift
from the gauge tip to the endpoint. The proof cuts at the last zero. -/
theorem footballGauge_tip_length_lower (k l : ℕ) (C a b : ℝ) (w : ℝ → ℂ)
    (hk : 0 < k) (hab : a ≤ b) (hd : ContDiff ℝ 1 w)
    (hw : MapsTo w (Icc a b) (footballGaugeDisk l C)) (ha : w a = 0) (hb : w b ≠ 0) :
    footballRadialPrimitive k l C ‖w b‖ ≤ footballGaugeCurveLength k l C w a b := by
  let Z := Icc a b ∩ w ⁻¹' ({0} : Set ℂ)
  let c := sSup Z
  have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hd.continuous)
  have hc : c ∈ Z := hZ.sSup_mem ⟨a, ⟨le_rfl,hab⟩,ha⟩
  have hca : a ≤ c := hc.1.1
  have hcb : c < b := lt_of_le_of_ne hc.1.2 (fun e => hb (e ▸ hc.2))
  have hc0 : w c = 0 := hc.2
  have hC : 0 < C := by
    have h := hw hc.1
    change (l : ℝ) * Complex.normSq (w c) < C at h
    simpa [hc0] using h
  let G := footballGaugeSpeed k l C w
  have hs : ContinuousOn G (Icc a b) := gaugeSpeed_continuousOn k l C w hk hd hw
  have hL : Tendsto (fun s => footballRadialPrimitive k l C ‖w s‖) (𝓝 c) (𝓝 0) := by
    have hp := (radialPrimitive_hasDeriv k l C 0 hk (by simpa using hC) le_rfl).continuousAt
    have hp' : ContinuousAt (footballRadialPrimitive k l C) ‖w c‖ := by
      simpa only [hc0,norm_zero] using hp
    have hn : Tendsto (fun s : ℝ => ‖w s‖) (𝓝 c) (𝓝 ‖w c‖) :=
      ((hd.continuous.continuousAt (x := c)).norm).tendsto
    have hh := hp'.tendsto.comp hn
    simpa [Function.comp_def,hc0,footballRadialPrimitive] using hh
  have hT := ((tendsto_const_nhds (x := footballRadialPrimitive k l C ‖w b‖)).sub hL)
  simp only [sub_zero] at hT
  letI : NeBot (𝓝[Ioo c b] c) := left_nhdsWithin_Ioo_neBot hcb
  apply le_of_tendsto (x := 𝓝[Ioo c b] c) (hT.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with d hd'
  have had : a ≤ d := hca.trans hd'.1.le
  have hdb : d ≤ b := hd'.2.le
  have hsub : Icc d b ⊆ Icc a b := Icc_subset_Icc_left had
  have hn (t : ℝ) (ht : t ∈ Icc d b) : w t ≠ 0 := by
    intro ht0
    have hz : t ∈ Z := ⟨hsub ht,ht0⟩
    have hbounded : BddAbove Z := ⟨b,fun _ h => h.1.2⟩
    exact (not_lt_of_ge (le_csSup hbounded hz)) (lt_of_lt_of_le hd'.1 ht.1)
  have h := footballGauge_radialPrimitive_sub_le k l C d b w hk hdb hd (hw.mono hsub subset_rfl) hn
  apply h.trans
  unfold footballGaugeCurveLength
  have hi (x y : ℝ) (hxy : x ≤ y) (hsub' : Icc x y ⊆ Icc a b) : IntervalIntegrable G volume x y := by
    rw [← uIcc_of_le hxy] at hsub'
    exact (hs.mono hsub').intervalIntegrable
  have hadI := hi a d had (Icc_subset_Icc_right hdb)
  have hdbI := hi d b hdb hsub
  change (∫ t in d..b,G t) ≤ ∫ t in a..b,G t
  rw [← intervalIntegral.integral_add_adjacent_intervals hadI hdbI]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg_of_forall had (fun _ => Real.sqrt_nonneg _))

def footballGaugeTipLiftLengths (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (y : footballGaugeDisk l C) : Set ℝ :=
  {L | ∃ (a b : ℝ) (w : ℝ → ℂ) (hab : a ≤ b)
      (hw : MapsTo w (Icc a b) (footballGaugeDisk l C)),
    ContDiff ℝ 1 w ∧ w a = 0 ∧
    footballNorthOrbitMap k l C hk ⟨w b, hw ⟨hab,le_rfl⟩⟩ =
      footballNorthOrbitMap k l C hk y ∧
    L = footballGaugeCurveLength k l C w a b}

theorem footballGaugeTipLiftLengths_isLeast_radial (k l : ℕ) (C r : ℝ) (hk : 0 < k)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 < r) :
    let y : footballGaugeDisk l C := ⟨(r : ℂ), by
      change (l : ℝ) * Complex.normSq (r : ℂ) < C
      rwa [Complex.normSq_ofReal, ← pow_two]⟩
    IsLeast (footballGaugeTipLiftLengths k l C hk y) (footballRadialPrimitive k l C r) := by
  intro y
  constructor
  · have hmap : MapsTo footballRadialCurve (Icc 0 r) (footballGaugeDisk l C) := by
      intro t ht
      have H : t^2 ≤ r^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),mul_nonneg hr0.le (sub_nonneg.mpr ht.2)]
      change (l : ℝ) * Complex.normSq (t : ℂ) < C
      rw [Complex.normSq_ofReal, ← pow_two]
      exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (l:ℝ))).trans_lt hr
    have hdiff : ContDiff ℝ 1 footballRadialCurve := Complex.ofRealCLM.contDiff
    exact ⟨0,r,footballRadialCurve,hr0.le,hmap,hdiff,by simp [footballRadialCurve],rfl,
      (footballRadialCurve_length k l C r hk hr hr0.le).symm⟩
  · rintro L ⟨a,b,w,hab,hw,hd,hw0,hq,rfl⟩
    obtain ⟨g,hg⟩ := (footballNorthOrbitMap_fiber k l C hk _ _).mp hq
    have hn : ‖w b‖ = r := by
      have H := congrArg norm hg
      change ‖((g.val : ℂ)^l) * w b‖ = ‖(r:ℂ)‖ at H
      simpa [norm_mul,norm_pow,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using H
    have hb : w b ≠ 0 := by
      intro e
      rw [e,norm_zero] at hn
      exact hr0.ne' hn.symm
    rw [← hn]
    exact footballGauge_tip_length_lower k l C a b w hk hab hd hw hw0 hb

/-- The infimum of the actual single-gauge C¹ lift lengths with endpoint
in the given orbit. No chart-switching path space is identified here. -/
theorem footballGaugeTipLiftLengths_inf_radial (k l : ℕ) (C r : ℝ) (hk : 0 < k)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 < r) :
    let y : footballGaugeDisk l C := ⟨(r : ℂ), by
      change (l : ℝ) * Complex.normSq (r : ℂ) < C
      rwa [Complex.normSq_ofReal, ← pow_two]⟩
    sInf (footballGaugeTipLiftLengths k l C hk y) = footballRadialPrimitive k l C r := by
  intro y
  have H := footballGaugeTipLiftLengths_isLeast_radial k l C r hk hr hr0
  exact le_antisymm (csInf_le ⟨_,H.2⟩ H.1) (le_csInf ⟨_,H.1⟩ H.2)

#print axioms footballGauge_radialComponent_sq_le
#print axioms footballGauge_speed_ge_radial
#print axioms footballGauge_radialPrimitive_sub_le
#print axioms footballGauge_tip_length_lower
#print axioms footballGaugeTipLiftLengths_isLeast_radial
#print axioms footballGaugeTipLiftLengths_inf_radial
end CannasHarness.Smooth.Ch24Football
