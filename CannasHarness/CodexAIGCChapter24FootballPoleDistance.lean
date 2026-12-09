import CannasHarness.CodexAIGCChapter24FootballSouthSwap

noncomputable section
open Set Filter Topology MeasureTheory
namespace CannasHarness.Smooth.Ch24Football

def footballPoleRadius (l : ℕ) (C : ℝ) : ℝ := Real.sqrt (C/l)

def footballNorthPole (k l : ℕ) (C : ℝ) (hk : 0 < k) (hC : 0 < C) : FootballQ k l C :=
  footballNorthOrbitMap k l C hk (footballNorthTipRep l C hC)

def footballSouthPole (k l : ℕ) (C : ℝ) (hl : 0 < l) (hC : 0 < C) : FootballQ k l C :=
  footballSouthOrbitMap k l C hl (footballNorthTipRep k C hC)

private theorem northPole_radius (k l : ℕ) (C : ℝ) (hk : 0 < k) (hC : 0 < C) :
    footballOrbitRadius k l C (footballNorthPole k l C hk hC) = 0 := by
  rw [footballNorthPole,footballOrbitRadius_north]
  exact norm_zero

private theorem southPole_radius (k l : ℕ) (C : ℝ) (hl : 0 < l) (hC : 0 < C) :
    footballOrbitRadius k l C (footballSouthPole k l C hl hC) = footballPoleRadius l C := by
  rw [footballSouthPole,footballOrbitRadius_south]
  simp only [footballNorthTipRep,footballGaugeRadius,map_zero,mul_zero,sub_zero,footballPoleRadius]

private theorem interior_square (l : ℕ) (C r : ℝ) (hl : 0 < l) (hC : 0 < C)
    (hr : 0 ≤ r) (hr' : r < footballPoleRadius l C) : (l : ℝ)*r^2 < C := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have H : (footballPoleRadius l C)^2 = C/l := Real.sq_sqrt (div_nonneg hC.le hlR.le)
  have Y : r^2 < (footballPoleRadius l C)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < footballPoleRadius l C + r from
      add_pos_of_pos_of_nonneg (hr.trans_lt hr') hr)]
  rw [H,lt_div_iff₀ hlR] at Y
  simpa [mul_comm] using Y

theorem footballPolePath_cutoff_lower (k l : ℕ) (C s L : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (hs : 0 ≤ s) (hs' : s < footballPoleRadius l C)
    (h : FootballFiniteGaugePath k l C hk hl (footballNorthPole k l C hk hC)
      (footballSouthPole k l C hl hC) L) : footballRadialPrimitive k l C s ≤ L := by
  have H := footballFiniteGaugePath_clipped_bound k l C s hk hl (interior_square l C s hl hC hs hs') hs h
  unfold footballClippedPotential at H
  rw [northPole_radius,southPole_radius,min_eq_left hs,min_eq_right hs'.le] at H
  simpa [footballRadialPrimitive] using H

def footballMatchingSouthRadius (k l : ℕ) (C r : ℝ) : ℝ :=
  footballGaugeRadius k l C (r:ℂ)

private theorem matching_radii (k l : ℕ) (C r : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    let u := footballMatchingSouthRadius k l C r
    0 < u ∧ (k:ℝ)*u^2 < C ∧ footballGaugeRadius l k C (u:ℂ) = r := by
  dsimp only
  let u := footballMatchingSouthRadius k l C r
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hD : 0 < (C-(l:ℝ)*r^2)/k := div_pos (sub_pos.mpr hR) hkR
  have hU : u = Real.sqrt ((C-(l:ℝ)*r^2)/k) := by
    unfold u footballMatchingSouthRadius footballGaugeRadius
    rw [Complex.normSq_ofReal,← pow_two]
  have hU2 : (k:ℝ)*u^2 = C-(l:ℝ)*r^2 := by
    rw [hU,Real.sq_sqrt hD.le,mul_div_cancel₀ _ hkR.ne']
  change 0 < u ∧ (k:ℝ)*u^2 < C ∧ footballGaugeRadius l k C (u:ℂ) = r
  refine ⟨by rw [hU]; exact Real.sqrt_pos.mpr hD,?_,?_⟩
  · rw [hU2]
    exact sub_lt_self _ (mul_pos hlR (sq_pos_of_pos hr))
  · unfold footballGaugeRadius
    rw [Complex.normSq_ofReal,← pow_two,hU2]
    have H : (C - (C-(l:ℝ)*r^2))/l = r^2 := by field_simp [hlR.ne']; ring
    rw [H,Real.sqrt_sq hr.le]

private theorem real_gauge_disk {l : ℕ} {C r : ℝ} (h : (l:ℝ)*r^2 < C) :
    (r:ℂ) ∈ footballGaugeDisk l C := by
  change (l:ℝ)*Complex.normSq (r:ℂ) < C
  rwa [Complex.normSq_ofReal,← pow_two]

theorem footballRealGaugeJoin (k l : ℕ) (C r : ℝ) (hk : 0 < k) (hl : 0 < l)
    (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    let u := footballMatchingSouthRadius k l C r
    footballNorthOrbitMap k l C hk ⟨(r:ℂ),real_gauge_disk hR⟩ =
      footballSouthOrbitMap k l C hl ⟨(u:ℂ),real_gauge_disk (matching_radii k l C r hk hl hr hR).2.1⟩ := by
  dsimp only
  let u := footballMatchingSouthRadius k l C r
  change footballQ_mk k l C _ = footballQ_mk k l C
    ((footballLevelSwap k l C).symm (footballNorthGaugeLevel l k C hl _))
  apply congrArg (footballQ_mk k l C)
  apply Subtype.ext
  show ((u:ℂ),(r:ℂ)) = ((u:ℂ),(footballGaugeRadius l k C (u:ℂ):ℂ))
  rw [(matching_radii k l C r hk hl hr hR).2.2]

def footballReverseRealRay (t : ℝ) : ℂ := footballRadialCurve (-t)

private theorem reverseRay_deriv (t : ℝ) : HasDerivAt footballReverseRealRay (-1:ℂ) t := by
  have H : HasDerivAt footballRadialCurve (1:ℂ) (-t) := (hasDerivAt_id (-t)).ofReal_comp
  have G := H.scomp t (hasDerivAt_id t).neg
  have E : (-1 : ℝ) • (1:ℂ) = -(1:ℂ) := neg_one_smul ℝ _
  change HasDerivAt footballReverseRealRay ((-1 : ℝ) • (1:ℂ)) t at G
  rwa [E] at G

private theorem reverseRay_length (k l : ℕ) (C u : ℝ) (hk : 0 < k)
    (hu : 0 ≤ u) (hU : (l:ℝ)*u^2 < C) :
    footballGaugeCurveLength k l C footballReverseRealRay (-u) 0 =
      footballRadialPrimitive k l C u := by
  have S (t : ℝ) :
      footballGaugeSpeed k l C footballReverseRealRay t =
        footballGaugeSpeed k l C footballRadialCurve (-t) := by
    have H : HasDerivAt footballRadialCurve (1:ℂ) (-t) := (hasDerivAt_id (-t)).ofReal_comp
    unfold footballGaugeSpeed
    rw [(reverseRay_deriv t).deriv,H.deriv]
    congr 1
    change footballGaugeBilinear k l C (footballRadialCurve (-t)) (-1) (-1) =
      footballGaugeBilinear k l C (footballRadialCurve (-t)) 1 1
    simp only [← footballGaugeBilinForm_apply, map_neg, LinearMap.neg_apply, neg_neg]
  unfold footballGaugeCurveLength
  simp_rw [S]
  rw [intervalIntegral.integral_comp_neg,neg_zero,neg_neg]
  exact footballRadialCurve_length k l C u hk hU hu

private theorem real_axis_disk_on (l : ℕ) (C r : ℝ) (hr : (l:ℝ)*r^2 < C) :
    MapsTo footballRadialCurve (Icc 0 r) (footballGaugeDisk l C) := by
  intro t ht
  have H : t^2 ≤ r^2 := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
      mul_nonneg (ht.1.trans ht.2) (sub_nonneg.mpr ht.2)]
  exact real_gauge_disk ((mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (l:ℝ))).trans_lt hr)

theorem footballPolePath_glued (k l : ℕ) (C r : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    FootballFiniteGaugePath k l C hk hl (footballNorthPole k l C hk hC)
      (footballSouthPole k l C hl hC)
      (footballRadialPrimitive k l C r +
        footballRadialPrimitive l k C (footballMatchingSouthRadius k l C r)) := by
  let u := footballMatchingSouthRadius k l C r
  have M := matching_radii k l C r hk hl hr hR
  have hmap := real_axis_disk_on l C r hR
  have hmap' : MapsTo footballReverseRealRay (Icc (-u) 0) (footballGaugeDisk k C) := by
    intro t ht
    exact real_axis_disk_on k C u M.2.1 ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hn : ContDiff ℝ 1 footballRadialCurve := Complex.ofRealCLM.contDiff
  have hs : ContDiff ℝ 1 footballReverseRealRay :=
    hn.comp (contDiff_id.neg)
  have h1 := FootballFiniteGaugePath.north (k := k) (l := l) (C := C) (hk := hk) (hl := hl)
    0 r footballRadialCurve hr.le hn hmap
  have h2 := FootballFiniteGaugePath.south (k := k) (l := l) (C := C) (hk := hk) (hl := hl)
    (-u) 0 footballReverseRealRay (neg_nonpos.mpr M.1.le) hs hmap'
  have E : (⟨footballReverseRealRay (-u), hmap' ⟨le_rfl,neg_nonpos.mpr M.1.le⟩⟩ :
      footballGaugeDisk k C) = ⟨(u:ℂ),real_gauge_disk M.2.1⟩ := by
    apply Subtype.ext
    simp [footballReverseRealRay,footballRadialCurve]
  have E' : (⟨footballReverseRealRay 0, hmap' ⟨neg_nonpos.mpr M.1.le,le_rfl⟩⟩ :
      footballGaugeDisk k C) = footballNorthTipRep k C hC := by
    apply Subtype.ext
    simp [footballReverseRealRay,footballRadialCurve,footballNorthTipRep]
  rw [E,E',reverseRay_length l k C u hl M.1.le M.2.1] at h2
  have h1' : FootballFiniteGaugePath k l C hk hl (footballNorthPole k l C hk hC)
      (footballNorthOrbitMap k l C hk ⟨(r:ℂ),real_gauge_disk hR⟩)
      (footballRadialPrimitive k l C r) := by
    rw [footballRadialPrimitive, ← footballRadialCurve_length k l C r hk hR hr.le]
    exact h1
  rw [footballRealGaugeJoin k l C r hk hl hr hR] at h1'
  exact FootballFiniteGaugePath.join h1' h2

private theorem primitive_continuousAt_zero (k l : ℕ) (C : ℝ) (hk : 0 < k) (hC : 0 < C) :
    ContinuousAt (footballRadialPrimitive k l C) 0 := by
  let F : ℝ → ℝ := fun t => Real.sqrt (footballGaugeRadialA k l C t)
  have hden : Continuous (fun r : ℝ => (k : ℝ) * (C-(l : ℝ)*r^2)) := by fun_prop
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (k : ℝ) * (C-(l : ℝ)*(0:ℝ)^2) ≠ 0 := by
    simpa using (mul_pos hkR hC).ne'
  have hcA : ContinuousAt (footballGaugeRadialA k l C) 0 :=
    continuousAt_const.add
      ((continuousAt_const.div hden.continuousAt hd0).mul (continuousAt_id.pow 2))
  have hcF : ContinuousAt F 0 := Real.continuous_sqrt.continuousAt.comp hcA
  have hmeas : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    unfold F footballGaugeRadialA
    fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0) (by simp)
    hmeas.stronglyMeasurableAtFilter hcF).continuousAt

def footballPoleCutoffValues (k l : ℕ) (C : ℝ) : Set ℝ :=
  footballRadialPrimitive k l C '' Ico 0 (footballPoleRadius l C)

theorem footballPoleDistance_eq_cutoffSup (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) :
    footballFiniteGaugeLengthInf k l C hk hl (footballNorthPole k l C hk hC)
      (footballSouthPole k l C hl hC) = sSup (footballPoleCutoffValues k l C) := by
  let p := footballPoleRadius l C
  let S := footballPoleCutoffValues k l C
  let P := {L : ℝ | FootballFiniteGaugePath k l C hk hl (footballNorthPole k l C hk hC)
    (footballSouthPole k l C hl hC) L}
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos hC hlR)
  have hS : S.Nonempty := ⟨_,0,⟨le_rfl,hp⟩,rfl⟩
  have hP : P.Nonempty := by
    have ht : 0 < p/2 := by linarith
    have ht' : p/2 < p := by linarith
    exact ⟨_,footballPolePath_glued k l C (p/2) hk hl hC ht
      (interior_square l C _ hl hC ht.le ht')⟩
  have hup (L : ℝ) (hL : L ∈ P) : ∀ x ∈ S, x ≤ L := by
    rintro x ⟨s,hs,rfl⟩
    exact footballPolePath_cutoff_lower k l C s L hk hl hC hs.1 hs.2 hL
  have hbounded : BddAbove S := by
    obtain ⟨L,hL⟩ := hP
    exact ⟨L,fun x hx => hup L hL x hx⟩
  have hlow : sSup S ≤ sInf P :=
    le_csInf hP (fun L hL => csSup_le hS (fun x hx => hup L hL x hx))
  change sInf P = sSup S
  apply le_antisymm _ hlow
  have hcont : Continuous (footballMatchingSouthRadius k l C) := by
    unfold footballMatchingSouthRadius footballGaugeRadius
    exact ((continuous_const.sub (continuous_const.mul (Complex.continuous_normSq.comp Complex.continuous_ofReal))).div_const _).sqrt
  have hz : footballMatchingSouthRadius k l C p = 0 := by
    have he : p^2 = C/l := Real.sq_sqrt (div_nonneg hC.le hlR.le)
    unfold footballMatchingSouthRadius footballGaugeRadius
    rw [Complex.normSq_ofReal,← pow_two,he,mul_div_cancel₀ _ hlR.ne',sub_self,zero_div,Real.sqrt_zero]
  have hh : Tendsto (footballMatchingSouthRadius k l C) (𝓝[Ioo 0 p] p) (𝓝 0) := by
    rw [← hz]
    exact hcont.continuousAt.continuousWithinAt
  have ht := (primitive_continuousAt_zero l k C hl hC).tendsto.comp hh
  have ht' : Tendsto (fun r => sSup S + footballRadialPrimitive l k C (footballMatchingSouthRadius k l C r))
      (𝓝[Ioo 0 p] p) (𝓝 (sSup S)) := by
    simpa [Function.comp_def,footballRadialPrimitive] using tendsto_const_nhds.add ht
  letI : NeBot (𝓝[Ioo 0 p] p) := right_nhdsWithin_Ioo_neBot hp
  apply ge_of_tendsto ht'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hR : (l:ℝ)*r^2 < C := interior_square l C r hl hC hr.1.le hr.2
  have hJ := footballPolePath_glued k l C r hk hl hC hr.1 hR
  have hB : BddBelow P := ⟨sSup S,fun L hL => csSup_le hS (fun x hx => hup L hL x hx)⟩
  have H := csInf_le hB (show _ ∈ P from hJ)
  have HS : footballRadialPrimitive k l C r ≤ sSup S :=
    le_csSup hbounded ⟨r,⟨hr.1.le,hr.2⟩,rfl⟩
  linarith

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

/-- The increasing regular cutoff lengths tend to the actual pole-to-pole
finite-gauge path infimum. This uses no definition at the singular endpoint. -/
theorem footballNorthPrimitive_tendsto_poleDistance (k l : ℕ) (C : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) :
    Tendsto (footballRadialPrimitive k l C) (𝓝[<] footballPoleRadius l C)
      (𝓝 (footballFiniteGaugeLengthInf k l C hk hl (footballNorthPole k l C hk hC)
        (footballSouthPole k l C hl hC))) := by
  let p := footballPoleRadius l C
  let R := footballRadialPrimitive k l C
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos hC hlR)
  have hne : (Ioo 0 p).Nonempty := nonempty_Ioo.mpr hp
  have hm : MonotoneOn R (Ico 0 p) := by
    intro x hx y hy hxy
    exact primitive_mono k l C x y hk hx.1 hxy (interior_square l C y hl hC hy.1 hy.2)
  obtain ⟨r,hr⟩ := hne
  have hne : (Ioo 0 p).Nonempty := ⟨r,hr⟩
  have hR : (l:ℝ)*r^2 < C := interior_square l C r hl hC hr.1.le hr.2
  have hJ := footballPolePath_glued k l C r hk hl hC hr.1 hR
  have hb : BddAbove (R '' Ico 0 p) := by
    refine ⟨footballRadialPrimitive k l C r +
      footballRadialPrimitive l k C (footballMatchingSouthRadius k l C r),?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact footballPolePath_cutoff_lower k l C s _ hk hl hC hs.1 hs.2 hJ
  have hsub : Ioo 0 p ⊆ Ico 0 p := fun _ h => ⟨h.1.le,h.2⟩
  have himg := image_mono (f := R) hsub
  have hb' := hb.mono himg
  have he : sSup (R '' Ico 0 p) = sSup (R '' Ioo 0 p) := by
    apply le_antisymm _ (csSup_le_csSup hb (hne.image R) himg)
    have hn' : (R '' Ico 0 p).Nonempty := ⟨R r,r,⟨hr.1.le,hr.2⟩,rfl⟩
    apply csSup_le hn'
    rintro _ ⟨s,hs,rfl⟩
    by_cases hzero : s = 0
    · rw [hzero]
      exact (hm ⟨le_rfl,hp⟩ ⟨hr.1.le,hr.2⟩ hr.1.le).trans
        (le_csSup hb' ⟨r,hr,rfl⟩)
    · exact le_csSup hb' ⟨s,⟨lt_of_le_of_ne hs.1 (Ne.symm hzero),hs.2⟩,rfl⟩
  rw [footballPoleDistance_eq_cutoffSup k l C hk hl hC]
  change Tendsto R (𝓝[<] p) (𝓝 (sSup (R '' Ico 0 p)))
  rw [he]
  exact (hm.mono hsub).tendsto_nhdsWithin_Ioo_left hne hb'

#print axioms footballPolePath_cutoff_lower
#print axioms footballRealGaugeJoin
#print axioms footballPolePath_glued
#print axioms footballPoleDistance_eq_cutoffSup
#print axioms footballNorthPrimitive_tendsto_poleDistance
end CannasHarness.Smooth.Ch24Football
