import CannasHarness.CodexAIGCChapter24FootballRadialMinimization

noncomputable section
open Set MeasureTheory Filter Topology
namespace CannasHarness.Smooth.Ch24Football

/-- Actual invariant radius of the second coordinate on the weighted circle quotient. -/
def footballOrbitRadius (k l : ℕ) (C : ℝ) : FootballQ k l C → ℝ := by
  letI := footballLevelAction k l (-C/2)
  refine Quotient.lift (fun z : FootballLevel k l (-C/2) => ‖z.val.2‖) ?_
  intro z z' h
  change MulAction.orbitRel Circle _ z z' at h
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
  obtain ⟨g,hg⟩ := h
  have H := congrArg (fun x : FootballLevel k l (-C/2) => ‖x.val.2‖) hg
  change ‖(g : ℂ)^l * z'.val.2‖ = ‖z.val.2‖ at H
  simpa [norm_mul, norm_pow, Circle.norm_coe] using H.symm

theorem footballOrbitRadius_north (k l : ℕ) (C : ℝ) (hk : 0 < k)
    (x : footballGaugeDisk l C) :
    footballOrbitRadius k l C (footballNorthOrbitMap k l C hk x) = ‖x.val‖ := rfl

theorem footballOrbitRadius_south (k l : ℕ) (C : ℝ) (hl : 0 < l)
    (x : footballGaugeDisk k C) :
    footballOrbitRadius k l C (footballSouthOrbitMap k l C hl x) =
      footballGaugeRadius l k C x.val := by
  change ‖(footballGaugeRadius l k C x.val : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ footballGaugeRadius l k C _ from Real.sqrt_nonneg _)]

private theorem swapped_branch_norm (k l : ℕ) (C : ℝ) (u₀ u : ℂ) :
    ‖footballOverlapMap l k C u₀ u‖ = footballGaugeRadius l k C u := by
  unfold footballOverlapMap
  rw [norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ footballGaugeRadius l k C _ from Real.sqrt_nonneg _)]

/-- South-chart speed controls the derivative of the genuine northern
orbit radius on the overlap, through the actual local gauge transition. -/
theorem footballSouth_speed_ge_orbitRadial (k l : ℕ) (C : ℝ) (γ : ℝ → ℂ) (t : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hw : γ t ∈ footballGaugeDisk k C)
    (hn : γ t ≠ 0) (hd : DifferentiableAt ℝ γ t) :
    Real.sqrt (footballGaugeRadialA k l C (footballGaugeRadius l k C (γ t))) *
        |deriv (fun s => footballGaugeRadius l k C (γ s)) t| ≤
      footballGaugeSpeed l k C γ t := by
  let T := footballOverlapMap l k C (γ t)
  let J := fderiv ℝ T (γ t)
  let β : ℝ → ℂ := T ∘ γ
  have hT : DifferentiableAt ℝ T (γ t) :=
    (footballOverlapMap_contDiffAt l k C (γ t) hl hw hn).differentiableAt (by simp)
  have hβ : HasDerivAt β (J (deriv γ t)) t := hT.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hS := footballOverlapMap_matches_south l k C (γ t) (γ t) hl hk hw hn
  have hp := footballGauge_speed_ge_radial k l C β t hk hS.1
    (footballOverlapMap_ne_zero l k C (γ t) (γ t) hl hw) hβ.differentiableAt
  have hnorm : (fun s => ‖β s‖) = fun s => footballGaugeRadius l k C (γ s) := by
    funext s
    exact swapped_branch_norm k l C (γ t) (γ s)
  rw [hnorm] at hp
  have hval : ‖β t‖ = footballGaugeRadius l k C (γ t) := congrFun hnorm t
  rw [hval] at hp
  have he := footballOverlap_bilinear_pullback l k C (γ t) (deriv γ t) (deriv γ t) hl hk hw hn
  unfold footballGaugeSpeed at hp ⊢
  rw [hβ.deriv] at hp
  change Real.sqrt (footballGaugeRadialA k l C (footballGaugeRadius l k C (γ t))) *
    |deriv (fun s => footballGaugeRadius l k C (γ s)) t| ≤
      Real.sqrt (footballGaugeBilinear k l C (T (γ t)) (J (deriv γ t)) (J (deriv γ t))) at hp
  rw [he] at hp
  exact hp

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
    have H : t^2 ≤ r^2 := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),mul_nonneg hr0 (sub_nonneg.mpr ht.2)]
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

private theorem control_length (k l : ℕ) (C a b : ℝ) {ρ speed : ℝ → ℝ} {U : Set ℝ}
    (hk : 0 < k) (hab : a ≤ b) (ho : IsOpen U) (hs : Icc a b ⊆ U)
    (hρ : ContDiffOn ℝ 1 ρ U) (hspeed : ContinuousOn speed (Icc a b))
    (hgood : ∀ t ∈ Icc a b, 0 ≤ ρ t ∧ (l : ℝ)*(ρ t)^2 < C)
    (hbound : ∀ t ∈ Icc a b,
      Real.sqrt (footballGaugeRadialA k l C (ρ t)) * |deriv ρ t| ≤ speed t) :
    |footballRadialPrimitive k l C (ρ b) - footballRadialPrimitive k l C (ρ a)| ≤
      ∫ t in a..b, speed t := by
  let F : ℝ → ℝ := fun t => Real.sqrt (footballGaugeRadialA k l C t)
  let v : ℝ → ℝ := fun t => F (ρ t) * deriv ρ t
  have hder (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (footballRadialPrimitive k l C ∘ ρ) (v t) t := by
    have hD := ((hρ t (hs ht)).contDiffAt (ho.mem_nhds (hs ht))).differentiableAt (by decide)
    exact (radialPrimitive_hasDeriv k l C _ hk (hgood t ht).2 (hgood t ht).1).comp t hD.hasDerivAt
  have hcF : ContinuousOn (F ∘ ρ) (Icc a b) :=
    (radialF_continuousOn k l C hk).comp ((hρ.continuousOn).mono hs) (fun t ht => (hgood t ht).2)
  have hcv : ContinuousOn v (Icc a b) :=
    hcF.mul ((hρ.continuousOn_deriv_of_isOpen ho (by decide)).mono hs)
  have hI : IntervalIntegrable v volume a b := (uIcc_of_le hab ▸ hcv).intervalIntegrable
  have hIS : IntervalIntegrable speed volume a b := (uIcc_of_le hab ▸ hspeed).intervalIntegrable
  have hIA : IntervalIntegrable (fun t => |v t|) volume a b :=
    (uIcc_of_le hab ▸ hcv.abs).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := footballRadialPrimitive k l C ∘ ρ) (fun t ht => hder t ((uIcc_of_le hab) ▸ ht)) hI
  simp only [Function.comp_apply] at he
  rw [← he]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  apply intervalIntegral.integral_mono_on hab hIA hIS
  intro t ht
  change |F (ρ t) * deriv ρ t| ≤ speed t
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hbound t ht

theorem footballSouth_primitive_sub_abs_le (k l : ℕ) (C a b : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hl : 0 < l) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk k C))
    (hn : ∀ t ∈ Icc a b, γ t ≠ 0) :
    |footballRadialPrimitive k l C (footballGaugeRadius l k C (γ b)) -
      footballRadialPrimitive k l C (footballGaugeRadius l k C (γ a))| ≤
      footballGaugeCurveLength l k C γ a b := by
  let U := γ ⁻¹' footballGaugeDisk k C
  have hU : IsOpen U := (footballGaugeDisk_isOpen k C).preimage hd.continuous
  have hρ : ContDiffOn ℝ 1 (footballGaugeRadius l k C ∘ γ) U := by
    exact ((footballGaugeRadius_contDiffOn l k C hl).of_le (by simp)).comp hd.contDiffOn (fun _ h => h)
  apply control_length k l C a b hk hab hU hg hρ (gaugeSpeed_continuousOn l k C γ hl hd hg)
  · intro t ht
    let u := γ t
    let ρ := footballGaugeRadius l k C u
    have hu := hg ht
    have hlR : (0:ℝ) < l := by exact_mod_cast hl
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    have hρsq : ρ^2 = (C-(k:ℝ)*Complex.normSq u)/l :=
      Real.sq_sqrt (div_nonneg (sub_pos.mpr hu).le hlR.le)
    change 0 ≤ ρ ∧ (l:ℝ)*ρ^2 < C
    refine ⟨Real.sqrt_nonneg _,?_⟩
    rw [hρsq,mul_div_cancel₀ _ hlR.ne']
    exact sub_lt_self _ (mul_pos hkR (Complex.normSq_pos.mpr (hn t ht)))
  · intro t ht
    exact footballSouth_speed_ge_orbitRadial k l C γ t hk hl (hg ht) (hn t ht) (hd.differentiable (by decide) t)

theorem footballNorth_primitive_sub_abs_le_punctured (k l : ℕ) (C a b : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C))
    (hn : ∀ t ∈ Icc a b, γ t ≠ 0) :
    |footballRadialPrimitive k l C ‖γ b‖ - footballRadialPrimitive k l C ‖γ a‖| ≤
      footballGaugeCurveLength k l C γ a b := by
  let U := {t : ℝ | γ t ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hd.continuous continuous_const
  have hρ : ContDiffOn ℝ 1 (fun t => ‖γ t‖) U := hd.contDiffOn.norm ℝ (fun _ h => h)
  apply control_length k l C a b hk hab hU hn hρ (gaugeSpeed_continuousOn k l C γ hk hd hg)
  · intro t ht
    exact ⟨norm_nonneg _, (Complex.sq_norm (γ t)).symm ▸ hg ht⟩
  · intro t ht
    exact footballGauge_speed_ge_radial k l C γ t hk (hg ht) (hn t ht) (hd.differentiable (by decide) t)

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

private theorem primitive_tendsto_zero (k l : ℕ) (C c : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hC : 0 < C) (hγ : Continuous γ) (hc : γ c = 0) :
    Tendsto (fun s => footballRadialPrimitive k l C ‖γ s‖) (𝓝 c) (𝓝 0) := by
  have hr := (radialPrimitive_hasDeriv k l C 0 hk (by simpa using hC) le_rfl).continuousAt
  have hn : Tendsto (fun s : ℝ => ‖γ s‖) (𝓝 c) (𝓝 0) := by
    simpa only [hc,norm_zero] using ((hγ.continuousAt (x := c)).norm).tendsto
  simpa [Function.comp_def,footballRadialPrimitive] using hr.tendsto.comp hn

theorem footballNorth_primitive_sub_abs_le (k l : ℕ) (C a b : ℝ) (γ : ℝ → ℂ)
    (hk : 0 < k) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
    (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C)) :
    |footballRadialPrimitive k l C ‖γ b‖ - footballRadialPrimitive k l C ‖γ a‖| ≤
      footballGaugeCurveLength k l C γ a b := by
  let Z := Icc a b ∩ γ ⁻¹' ({0} : Set ℂ)
  by_cases hz : Z.Nonempty
  · have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hd.continuous)
    let c := sInf Z
    have hc : c ∈ Z := hZ.sInf_mem hz
    have hc0 : γ c = 0 := hc.2
    have hC : 0 < C := by
      have H := hg hc.1
      change (l : ℝ)*Complex.normSq (γ c) < C at H
      simpa [hc0] using H
    have hL0 : 0 ≤ footballGaugeCurveLength k l C γ a b :=
      intervalIntegral.integral_nonneg_of_forall hab (fun _ => Real.sqrt_nonneg _)
    have right : footballRadialPrimitive k l C ‖γ b‖ ≤ footballGaugeCurveLength k l C γ a b := by
      by_cases hb : γ b = 0
      · simpa [hb,footballRadialPrimitive] using hL0
      · have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.1
        exact (footballGauge_tip_length_lower k l C c b γ hk hc.1.2 hd (hg.mono hsub subset_rfl) hc0 hb).trans
          (length_subinterval_le k l C a b c b γ hk hc.1.1 hc.1.2 le_rfl hd hg)
    have left : footballRadialPrimitive k l C ‖γ a‖ ≤ footballGaugeCurveLength k l C γ a b := by
      by_cases ha : γ a = 0
      · simpa [ha,footballRadialPrimitive] using hL0
      · have hac : a < c := lt_of_le_of_ne hc.1.1 (fun he => ha (he.symm ▸ hc0))
        letI : NeBot (𝓝[Ioo a c] c) := right_nhdsWithin_Ioo_neBot hac
        have hT := ((tendsto_const_nhds (x := footballRadialPrimitive k l C ‖γ a‖)).sub
          (primitive_tendsto_zero k l C c γ hk hC hd.continuous hc0)).abs
        simp only [sub_zero,abs_of_nonneg (primitive_nonneg k l C _ (norm_nonneg _))] at hT
        apply le_of_tendsto (x := 𝓝[Ioo a c] c) (hT.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htab : t ≤ b := ht.2.le.trans hc.1.2
        have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htab
        have hn (s : ℝ) (hs : s ∈ Icc a t) : γ s ≠ 0 := by
          intro he
          have hbdd : BddBelow Z := ⟨a,fun _ h => h.1.1⟩
          exact (not_lt_of_ge (csInf_le hbdd (show s ∈ Z from ⟨hsub hs,he⟩))) (hs.2.trans_lt ht.2)
        rw [abs_sub_comm]
        exact (footballNorth_primitive_sub_abs_le_punctured k l C a t γ hk ht.1.le hd
          (hg.mono hsub subset_rfl) hn).trans
          (length_subinterval_le k l C a b a t γ hk le_rfl ht.1.le htab hd hg)
    apply abs_le.mpr
    constructor <;> linarith [primitive_nonneg k l C ‖γ a‖ (norm_nonneg _),
      primitive_nonneg k l C ‖γ b‖ (norm_nonneg _)]
  · exact footballNorth_primitive_sub_abs_le_punctured k l C a b γ hk hab hd hg
      (fun t ht he => hz ⟨t,ht,he⟩)

/-- Finite concatenations of actual gauge lifts with matching endpoints in
the literal quotient. South pieces must avoid the south tip: the path class
stays within the northern orbit-open, but need not use its own gauge alone. -/
inductive FootballNorthRegionPath (k l : ℕ) (C : ℝ) (hk : 0 < k) (hl : 0 < l) :
    FootballQ k l C → FootballQ k l C → ℝ → Prop where
  | north (a b : ℝ) (γ : ℝ → ℂ) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
      (hg : MapsTo γ (Icc a b) (footballGaugeDisk l C)) :
      FootballNorthRegionPath k l C hk hl
        (footballNorthOrbitMap k l C hk ⟨γ a,hg ⟨le_rfl,hab⟩⟩)
        (footballNorthOrbitMap k l C hk ⟨γ b,hg ⟨hab,le_rfl⟩⟩)
        (footballGaugeCurveLength k l C γ a b)
  | south (a b : ℝ) (γ : ℝ → ℂ) (hab : a ≤ b) (hd : ContDiff ℝ 1 γ)
      (hg : MapsTo γ (Icc a b) (footballGaugeDisk k C))
      (hn : ∀ t ∈ Icc a b, γ t ≠ 0) :
      FootballNorthRegionPath k l C hk hl
        (footballSouthOrbitMap k l C hl ⟨γ a,hg ⟨le_rfl,hab⟩⟩)
        (footballSouthOrbitMap k l C hl ⟨γ b,hg ⟨hab,le_rfl⟩⟩)
        (footballGaugeCurveLength l k C γ a b)
  | join {p q s : FootballQ k l C} {L M : ℝ}
      (hp : FootballNorthRegionPath k l C hk hl p q L)
      (hq : FootballNorthRegionPath k l C hk hl q s M) :
      FootballNorthRegionPath k l C hk hl p s (L+M)

theorem footballNorthRegionPath_radial_bound (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) {p q : FootballQ k l C} {L : ℝ}
    (H : FootballNorthRegionPath k l C hk hl p q L) :
    |footballRadialPrimitive k l C (footballOrbitRadius k l C q) -
      footballRadialPrimitive k l C (footballOrbitRadius k l C p)| ≤ L := by
  let R := fun q => footballRadialPrimitive k l C (footballOrbitRadius k l C q)
  change |R q - R p| ≤ L
  induction H with
  | north a b γ hab hd hg =>
      exact footballNorth_primitive_sub_abs_le k l C a b γ hk hab hd hg
  | south a b γ hab hd hg hn =>
      dsimp only [R]
      rw [footballOrbitRadius_south, footballOrbitRadius_south]
      exact footballSouth_primitive_sub_abs_le k l C a b γ hk hl hab hd hg hn
  | @join p q s L M hp hq ihp ihq =>
      calc
        _ = |(R s - R q) + (R q - R p)| := by ring_nf
        _ ≤ |R s - R q| + |R q - R p| := abs_add_le _ _
        _ ≤ L + M := by rw [add_comm L M]; exact add_le_add ihq ihp

/-- For the finite two-gauge path class constrained to the north orbit
region, the straight radial path realizes the exact length infimum. -/
theorem footballNorthRegionPath_tip_inf (k l : ℕ) (C r : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hr : (l : ℝ)*r^2 < C) (hr0 : 0 < r) :
    let x : footballGaugeDisk l C := ⟨0, by
      change (l:ℝ)*Complex.normSq (0:ℂ) < C
      have hC : 0 < C := (mul_nonneg (by positivity) (sq_nonneg r)).trans_lt hr
      simpa using hC⟩
    let y : footballGaugeDisk l C := ⟨(r:ℂ), by
      change (l:ℝ)*Complex.normSq (r:ℂ) < C
      rwa [Complex.normSq_ofReal, ← pow_two]⟩
    sInf {L : ℝ | FootballNorthRegionPath k l C hk hl
      (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) L} =
      footballRadialPrimitive k l C r := by
  intro x y
  let P := {L : ℝ | FootballNorthRegionPath k l C hk hl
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
    change FootballNorthRegionPath k l C hk hl
      (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) _
    rw [footballRadialPrimitive, ← footballRadialCurve_length k l C r hk hr hr0.le]
    exact FootballNorthRegionPath.north 0 r footballRadialCurve hr0.le hdiff hmap
  have hlow (L : ℝ) (hL : L ∈ P) : footballRadialPrimitive k l C r ≤ L := by
    have H := footballNorthRegionPath_radial_bound k l C hk hl
      (show FootballNorthRegionPath k l C hk hl
        (footballNorthOrbitMap k l C hk x) (footballNorthOrbitMap k l C hk y) L from hL)
    rw [footballOrbitRadius_north, footballOrbitRadius_north] at H
    change |footballRadialPrimitive k l C ‖(r:ℂ)‖ -
      footballRadialPrimitive k l C ‖(0:ℂ)‖| ≤ L at H
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,norm_zero] at H
    have hzero : footballRadialPrimitive k l C 0 = 0 := by simp [footballRadialPrimitive]
    rw [hzero,sub_zero,abs_of_nonneg (primitive_nonneg k l C r hr0.le)] at H
    exact H
  exact le_antisymm (csInf_le ⟨_,hlow⟩ hmem) (le_csInf ⟨_,hmem⟩ hlow)

#print axioms footballOrbitRadius
#print axioms footballOrbitRadius_north
#print axioms footballOrbitRadius_south
#print axioms footballSouth_speed_ge_orbitRadial
#print axioms footballSouth_primitive_sub_abs_le
#print axioms footballNorth_primitive_sub_abs_le_punctured
#print axioms footballNorth_primitive_sub_abs_le
#print axioms footballNorthRegionPath_radial_bound
#print axioms footballNorthRegionPath_tip_inf
end CannasHarness.Smooth.Ch24Football
