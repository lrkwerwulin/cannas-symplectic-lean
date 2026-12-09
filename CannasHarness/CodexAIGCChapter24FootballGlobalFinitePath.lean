import CannasHarness.CodexAIGCChapter24FootballChartwiseDistance

noncomputable section
open Set MeasureTheory Filter Topology
namespace CannasHarness.Smooth.Ch24Football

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

private theorem length_subinterval_le (k l : ℕ) (C a b c d : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C)) :
    footballGaugeCurveLength k l C γ c d ≤ footballGaugeCurveLength k l C γ a b := by
  let G := footballGaugeSpeed k l C γ
  have hs : ContinuousOn G (Icc a b) := gaugeSpeed_continuousOn k l C γ hk hd hg
  have hi (x y : ℝ) (hxy : x ≤ y) (hx : a ≤ x) (hy : y ≤ b) : IntervalIntegrable G volume x y := by
    have H : uIcc x y ⊆ Icc a b := by
      rw [uIcc_of_le hxy]
      exact Icc_subset_Icc hx hy
    exact (hs.mono H).intervalIntegrable
  have hacI := hi a c hac le_rfl (hcd.trans hdb)
  have hcdI := hi c d hcd hac hdb
  have hdbI := hi d b hdb (hac.trans hcd) le_rfl
  have hn (x y : ℝ) (hxy : x ≤ y) : 0 ≤ ∫ t in x..y,G t :=
    intervalIntegral.integral_nonneg_of_forall hxy (fun _ => Real.sqrt_nonneg _)
  change (∫ t in c..d,G t) ≤ ∫ t in a..b,G t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hacI.trans hcdI) hdbI,
    ← intervalIntegral.integral_add_adjacent_intervals hacI hcdI]
  linarith [hn a c hac,hn d b hdb]

private theorem primitive_nonneg (k l : ℕ) (C r : ℝ) (hr : 0 ≤ r) :
    0 ≤ footballRadialPrimitive k l C r :=
  intervalIntegral.integral_nonneg_of_forall hr (fun _ => Real.sqrt_nonneg _)

private theorem primitive_mono (k l : ℕ) (C a b : ℝ) (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : (l:ℝ)*b^2 < C) :
    footballRadialPrimitive k l C a ≤ footballRadialPrimitive k l C b := by
  have hc := radialF_continuousOn k l C hk
  have hsub : Icc 0 b ⊆ {t : ℝ | (l:ℝ)*t^2 < C} := by
    intro t ht
    have H : t^2 ≤ b^2 := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
        mul_nonneg (ha.trans hab) (sub_nonneg.mpr ht.2)]
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (l:ℝ))).trans_lt hb
  have hi (x y : ℝ) (hxy : x ≤ y) (hx : 0 ≤ x) (hy : y ≤ b) :
      IntervalIntegrable (fun t => Real.sqrt (footballGaugeRadialA k l C t)) volume x y := by
    have H : uIcc x y ⊆ {t : ℝ | (l:ℝ)*t^2 < C} := by
      rw [uIcc_of_le hxy]
      exact (Icc_subset_Icc hx hy).trans hsub
    exact (hc.mono H).intervalIntegrable
  unfold footballRadialPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a ha le_rfl hab)
    (hi a b hab ha le_rfl)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hab (fun _ => Real.sqrt_nonneg _))

def footballClippedPotential (k l : ℕ) (C s : ℝ) (q : FootballQ k l C) : ℝ :=
  footballRadialPrimitive k l C (min (footballOrbitRadius k l C q) s)

private theorem north_cut_bound (k l : ℕ) (C s a b : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hs : (l:ℝ)*s^2 < C) (hs0 : 0 ≤ s)
    (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C)) :
    footballRadialPrimitive k l C (min ‖γ b‖ s) -
      footballRadialPrimitive k l C (min ‖γ a‖ s) ≤ footballGaugeCurveLength k l C γ a b := by
  have hnb : (l:ℝ)*‖γ b‖^2 < C := by rw [Complex.sq_norm]; exact hg ⟨hab,le_rfl⟩
  have hn : 0 ≤ footballGaugeCurveLength k l C γ a b :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => Real.sqrt_nonneg _)
  by_cases ha : s ≤ ‖γ a‖
  · rw [min_eq_right ha]
    have H := primitive_mono k l C (min ‖γ b‖ s) s hk
      (le_min (norm_nonneg _) hs0) (min_le_right _ _) hs
    linarith
  · rw [min_eq_left (le_of_lt (lt_of_not_ge ha))]
    have H := primitive_mono k l C (min ‖γ b‖ s) ‖γ b‖ hk
      (le_min (norm_nonneg _) hs0) (min_le_left _ _) hnb
    have h := footballNorth_primitive_sub_abs_le k l C a b γ hk hab hd hg
    have hh := (le_abs_self (footballRadialPrimitive k l C ‖γ b‖ -
      footballRadialPrimitive k l C ‖γ a‖)).trans h
    linarith

private theorem south_orbit_radius_center_lt_false (k l : ℕ) (C s : ℝ) (hl : 0 < l)
    (hs : (l:ℝ)*s^2 < C) (hs0 : 0 ≤ s) :
    ¬ footballGaugeRadius l k C (0:ℂ) ≤ s := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hC : 0 < C := (mul_nonneg hlR.le (sq_nonneg s)).trans_lt hs
  have h : (footballGaugeRadius l k C (0:ℂ))^2 = C/l := by
    simp only [footballGaugeRadius, map_zero, mul_zero, sub_zero]
    exact Real.sq_sqrt (div_nonneg hC.le hlR.le)
  intro he
  have H := sq_le_sq' (show -s ≤ footballGaugeRadius l k C (0:ℂ) from
    (neg_nonpos.mpr hs0).trans (Real.sqrt_nonneg _)) he
  rw [h] at H
  exact (not_le_of_gt hs) (by
    rw [div_le_iff₀ hlR] at H
    nlinarith)

private theorem south_cut_bound (k l : ℕ) (C s a b : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hl : 0 < l) (hs : (l:ℝ)*s^2 < C) (hs0 : 0 ≤ s)
    (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk k C)) :
    footballRadialPrimitive k l C (min (footballGaugeRadius l k C (γ b)) s) -
      footballRadialPrimitive k l C (min (footballGaugeRadius l k C (γ a)) s) ≤
      footballGaugeCurveLength l k C γ a b := by
  let ρ := fun t => footballGaugeRadius l k C (γ t)
  change footballRadialPrimitive k l C (min (ρ b) s) -
    footballRadialPrimitive k l C (min (ρ a) s) ≤ _
  have hc : Continuous ρ := by
    unfold ρ footballGaugeRadius
    exact (((continuous_const.sub (continuous_const.mul (Complex.continuous_normSq.comp hd.continuous))).div_const _).sqrt)
  have hρ (t : ℝ) : 0 ≤ ρ t := Real.sqrt_nonneg _
  have hn : 0 ≤ footballGaugeCurveLength l k C γ a b :=
    intervalIntegral.integral_nonneg_of_forall hab (fun _ => Real.sqrt_nonneg _)
  have hmono : footballRadialPrimitive k l C (min (ρ b) s) ≤ footballRadialPrimitive k l C s :=
    primitive_mono k l C _ s hk (le_min (hρ _) hs0) (min_le_right _ _) hs
  by_cases ha : s ≤ ρ a
  · rw [min_eq_right ha]
    linarith
  have ha' : ρ a < s := lt_of_not_ge ha
  rw [min_eq_left ha'.le]
  by_cases HP : ∃ t ∈ Icc a b, s ≤ ρ t
  · obtain ⟨t,ht,hts⟩ := HP
    let Z := Icc a b ∩ ρ ⁻¹' ({s} : Set ℝ)
    have hz : Z.Nonempty := by
      obtain ⟨u,hu,hue⟩ := intermediate_value_Icc ht.1 hc.continuousOn ⟨ha'.le,hts⟩
      exact ⟨u,⟨hu.1,hu.2.trans ht.2⟩,hue⟩
    have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
    let c := sInf Z
    have hcm : c ∈ Z := hZ.sInf_mem hz
    have hca : a ≤ c := hcm.1.1
    have hcb : c ≤ b := hcm.1.2
    have hcs : ρ c = s := hcm.2
    have hprefix (u : ℝ) (hu : u ∈ Icc a c) : ρ u ≤ s := by
      by_contra h
      have hu' : s < ρ u := lt_of_not_ge h
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hu.1 hc.continuousOn ⟨ha'.le,hu'.le⟩
      have hvZ : v ∈ Z := ⟨⟨hv.1,hv.2.trans (hu.2.trans hcb)⟩,he⟩
      have hle : c ≤ v := csInf_le ⟨a,fun _ h' => h'.1.1⟩ hvZ
      have hvu : v < u := lt_of_le_of_ne hv.2 (fun H => hu'.ne (H ▸ he).symm)
      exact (not_lt_of_ge hle) (hvu.trans_le hu.2)
    have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
    have hf (u : ℝ) (hu : u ∈ Icc a c) : γ u ≠ 0 := by
      intro H
      have hh := hprefix u hu
      change footballGaugeRadius l k C (γ u) ≤ s at hh
      rw [H] at hh
      exact south_orbit_radius_center_lt_false k l C s hl hs hs0 hh
    have h := footballSouth_primitive_sub_abs_le k l C a c γ hk hl hca hd (hg.mono hsub subset_rfl) hf
    change |footballRadialPrimitive k l C (ρ c) - footballRadialPrimitive k l C (ρ a)| ≤ _ at h
    rw [hcs] at h
    have hm := (le_abs_self (footballRadialPrimitive k l C s - footballRadialPrimitive k l C (ρ a))).trans
      (h.trans (length_subinterval_le l k C a b a c γ hl le_rfl hca hcb hd hg))
    linarith
  · have hbelow (t : ℝ) (ht : t ∈ Icc a b) : ρ t < s :=
      lt_of_not_ge (fun H => HP ⟨t,ht,H⟩)
    rw [min_eq_left (hbelow b ⟨hab,le_rfl⟩).le]
    have hf (t : ℝ) (ht : t ∈ Icc a b) : γ t ≠ 0 := by
      intro H
      have hh := (hbelow t ht).le
      change footballGaugeRadius l k C (γ t) ≤ s at hh
      rw [H] at hh
      exact south_orbit_radius_center_lt_false k l C s hl hs hs0 hh
    exact (le_abs_self _).trans (footballSouth_primitive_sub_abs_le k l C a b γ hk hl hab hd hg hf)

/-- All finite sequences of actual C¹ chart-lift pieces, joined at equal
points of the actual quotient. Neither chart excludes its own center. -/
inductive FootballFiniteGaugePath (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l) :
    FootballQ k l C → FootballQ k l C → ℝ → Prop where
  | north (a b : ℝ) (γ : ℝ → ℂ) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
      (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C)) :
      FootballFiniteGaugePath k l C hk hl
        (footballNorthOrbitMap k l C hk ⟨γ a,hg ⟨le_rfl,hab⟩⟩)
        (footballNorthOrbitMap k l C hk ⟨γ b,hg ⟨hab,le_rfl⟩⟩)
        (footballGaugeCurveLength k l C γ a b)
  | south (a b : ℝ) (γ : ℝ → ℂ) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
      (hg : MapsTo γ (Icc a b) (footballGaugeDisk k C)) :
      FootballFiniteGaugePath k l C hk hl
        (footballSouthOrbitMap k l C hl ⟨γ a,hg ⟨le_rfl,hab⟩⟩)
        (footballSouthOrbitMap k l C hl ⟨γ b,hg ⟨hab,le_rfl⟩⟩)
        (footballGaugeCurveLength l k C γ a b)
  | join {p q s : FootballQ k l C} {L M : ℝ}
      (hp : FootballFiniteGaugePath k l C hk hl p q L)
      (hq : FootballFiniteGaugePath k l C hk hl q s M) :
      FootballFiniteGaugePath k l C hk hl p s (L+M)

theorem footballFiniteGaugePath_clipped_bound (k l : ℕ) (C s : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hs : (l:ℝ)*s^2 < C) (hs0 : 0 ≤ s)
    {p q : FootballQ k l C} {L : ℝ} (H : FootballFiniteGaugePath k l C hk hl p q L) :
    footballClippedPotential k l C s q - footballClippedPotential k l C s p ≤ L := by
  induction H with
  | north a b γ hab hd hg =>
      unfold footballClippedPotential
      rw [footballOrbitRadius_north,footballOrbitRadius_north]
      exact north_cut_bound k l C s a b γ hk hs hs0 hab hd hg
  | south a b γ hab hd hg =>
      unfold footballClippedPotential
      rw [footballOrbitRadius_south,footballOrbitRadius_south]
      exact south_cut_bound k l C s a b γ hk hl hs hs0 hab hd hg
  | join hp hq ihp ihq => linarith

/-- Even allowing south-tip passage in finite chart-lift paths, the
straight radial path is minimizing to the specified target. -/
theorem footballFiniteGaugePath_tip_inf (k l : ℕ) (C r : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 < r) :
    let x : footballGaugeDisk l C := ⟨0, by
      change (l:ℝ)*Complex.normSq (0:ℂ) < C
      have hC : 0 < C := (mul_nonneg (by positivity) (sq_nonneg r)).trans_lt hr
      simpa using hC⟩
    let y : footballGaugeDisk l C := ⟨(r:ℂ), by
      change (l:ℝ)*Complex.normSq (r:ℂ) < C
      rwa [Complex.normSq_ofReal, ← pow_two]⟩
    sInf {L : ℝ | FootballFiniteGaugePath k l C hk hl
      (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) L} =
      footballRadialPrimitive k l C r := by
  intro x y
  let P := {L : ℝ | FootballFiniteGaugePath k l C hk hl
    (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) L}
  have hmap : MapsTo footballRadialCurve (Icc 0 r) (footballGaugeDisk l C) := by
    intro t ht
    have H : t^2 ≤ r^2 := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
        mul_nonneg hr0.le (sub_nonneg.mpr ht.2)]
    change (l:ℝ)*Complex.normSq (t:ℂ) < C
    rw [Complex.normSq_ofReal,← pow_two]
    exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (l:ℝ))).trans_lt hr
  have hdiff : ContDiff ℝ 1 footballRadialCurve := Complex.ofRealCLM.contDiff
  have hmem : footballRadialPrimitive k l C r ∈ P := by
    change FootballFiniteGaugePath k l C hk hl
      (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) _
    rw [footballRadialPrimitive, ← footballRadialCurve_length k l C r hk hr hr0.le]
    exact FootballFiniteGaugePath.north 0 r footballRadialCurve hr0.le hdiff hmap
  have hlow (L : ℝ) (hL : L ∈ P) : footballRadialPrimitive k l C r ≤ L := by
    have H := footballFiniteGaugePath_clipped_bound k l C r hk hl hr hr0.le
      (show FootballFiniteGaugePath k l C hk hl
        (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) L from hL)
    unfold footballClippedPotential at H
    rw [footballOrbitRadius_north, footballOrbitRadius_north] at H
    change footballRadialPrimitive k l C (min ‖(r:ℂ)‖ r) -
      footballRadialPrimitive k l C (min ‖(0:ℂ)‖ r) ≤ L at H
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,norm_zero,
      min_self,min_eq_left hr0.le] at H
    have hzero : footballRadialPrimitive k l C 0 = 0 := by simp [footballRadialPrimitive]
    rw [hzero,sub_zero] at H
    exact H
  exact le_antisymm (csInf_le ⟨_,hlow⟩ hmem) (le_csInf ⟨_,hmem⟩ hlow)

#print axioms footballClippedPotential
#print axioms footballFiniteGaugePath_clipped_bound
#print axioms footballFiniteGaugePath_tip_inf
end CannasHarness.Smooth.Ch24Football
