import CannasHarness.CodexAIGCChapter24FootballPoleDistance

noncomputable section
open Set Filter Topology MeasureTheory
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

private theorem interior_square (l : ℕ) (C r : ℝ) (hl : 0 < l) (hC : 0 < C)
    (hr : 0 ≤ r) (hr' : r < footballPoleRadius l C) : (l : ℝ)*r^2 < C := by
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have H : (footballPoleRadius l C)^2 = C/l := Real.sq_sqrt (div_nonneg hC.le hlR.le)
  have Y : r^2 < (footballPoleRadius l C)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < footballPoleRadius l C + r from
      add_pos_of_pos_of_nonneg (hr.trans_lt hr') hr)]
  rw [H,lt_div_iff₀ hlR] at Y
  simpa [mul_comm] using Y

def footballGluedPrimitive (k l : ℕ) (C r : ℝ) : ℝ :=
  footballRadialPrimitive k l C r +
    footballRadialPrimitive l k C (footballMatchingSouthRadius k l C r)

/-- On the regular overlap, the two radial speeds have opposite signs
and identical magnitude in the genuine real gauge transition. -/
theorem footballGluedPrimitive_hasDeriv_zero (k l : ℕ) (C r : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    HasDerivAt (footballGluedPrimitive k l C) 0 r := by
  let u := footballMatchingSouthRadius k l C r
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  let q : ℝ → ℝ := fun t => (C-(l:ℝ)*t^2)/k
  have hf : footballMatchingSouthRadius k l C = Real.sqrt ∘ q := by
    funext t
    unfold footballMatchingSouthRadius footballGaugeRadius q
    rw [Complex.normSq_ofReal,← pow_two]
    rfl
  have hq : 0 < q r := div_pos (sub_pos.mpr hR) hkR
  have hu : 0 < u := by
    change 0 < footballMatchingSouthRadius k l C r
    rw [hf]
    exact Real.sqrt_pos.mpr hq
  have hu2 : u^2 = q r := by
    change (footballMatchingSouthRadius k l C r)^2 = q r
    rw [hf,Function.comp_apply,Real.sq_sqrt hq.le]
  have hku : (k:ℝ)*u^2 = C-(l:ℝ)*r^2 := by
    rw [hu2]; unfold q; rw [mul_div_cancel₀ _ hkR.ne']
  have hsden : C-(k:ℝ)*u^2 = (l:ℝ)*r^2 := by linarith
  have hS : (k:ℝ)*u^2 < C := by
    rw [hku]
    exact sub_lt_self _ (mul_pos hlR (sq_pos_of_pos hr))
  let α := (l:ℝ)*r / ((k:ℝ)*u)
  have hα : 0 < α := div_pos (mul_pos hlR hr) (mul_pos hkR hu)
  have hqD : HasDerivAt q (-(l:ℝ)*(2*r)/k) r := by
    have H := (((hasDerivAt_id r).pow 2).const_mul (l:ℝ)).const_sub C |>.div_const (k:ℝ)
    have E : -(l:ℝ) * (2*r) / k = -((l:ℝ) * (((2:ℕ):ℝ) * id r ^ (2-1) * 1))/k := by
      norm_num
    rw [← E] at H
    exact H
  have huD : HasDerivAt (footballMatchingSouthRadius k l C) (-α) r := by
    rw [hf]
    have H := hqD.sqrt hq.ne'
    have he : Real.sqrt (q r) = u := by
      change _ = footballMatchingSouthRadius k l C r
      rw [hf]; rfl
    rw [he] at H
    have h : (-(l:ℝ)*(2*r)/k) / (2*u) = -α := by
      unfold α
      field_simp [hkR.ne',hu.ne']
    rw [h] at H
    exact H
  let A := footballGaugeRadialA k l C r
  let B := footballGaugeRadialA l k C u
  have ha : A = α^2 * B := by
    unfold A B α footballGaugeRadialA
    rw [← hku,hsden]
    field_simp [hkR.ne',hlR.ne',hu.ne',hr.ne']
    ring
  have hroot : Real.sqrt A = α * Real.sqrt B := by
    rw [ha,Real.sqrt_mul (sq_nonneg α),Real.sqrt_sq hα.le]
  have hN := radialPrimitive_hasDeriv k l C r hk hR hr.le
  have hS' := radialPrimitive_hasDeriv l k C u hl hS hu.le
  have H := hN.add (hS'.comp r huD)
  have hzero : Real.sqrt A + Real.sqrt B * (-α) = 0 := by rw [hroot]; ring
  change HasDerivAt (footballGluedPrimitive k l C) (Real.sqrt A + Real.sqrt B * (-α)) r at H
  rwa [hzero] at H

theorem footballGluedPrimitive_eq_poleDistance (k l : ℕ) (C r : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    footballGluedPrimitive k l C r =
      footballFiniteGaugeLengthInf k l C hk hl (footballNorthPole k l C hk hC)
        (footballSouthPole k l C hl hC) := by
  let p := footballPoleRadius l C
  let G := footballGluedPrimitive k l C
  let D := footballFiniteGaugeLengthInf k l C hk hl (footballNorthPole k l C hk hC)
    (footballSouthPole k l C hl hC)
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hp0 : 0 < p := Real.sqrt_pos.mpr (div_pos hC hlR)
  have hp2 : p^2 = C/l := Real.sq_sqrt (div_nonneg hC.le hlR.le)
  have hrp : r < p := by
    have H : r^2 < p^2 := by rw [hp2,lt_div_iff₀ hlR]; simpa [mul_comm] using hR
    by_contra! HH
    nlinarith [mul_nonneg (sub_nonneg.mpr HH) (add_nonneg hr.le hp0.le)]
  have hder (t : ℝ) (ht : t ∈ Ioo 0 p) : HasDerivAt G 0 t :=
    footballGluedPrimitive_hasDeriv_zero k l C t hk hl ht.1
      (interior_square l C t hl hC ht.1.le ht.2)
  have hdiff : DifferentiableOn ℝ G (Ioo 0 p) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have hzero : EqOn (deriv G) 0 (Ioo 0 p) := fun t ht => (hder t ht).deriv
  have he (t : ℝ) (ht : t ∈ Ioo 0 p) : G t = G r :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 p).isPreconnected hdiff hzero ht ⟨hr,hrp⟩
  have hc : Continuous (footballMatchingSouthRadius k l C) := by
    unfold footballMatchingSouthRadius footballGaugeRadius
    exact ((continuous_const.sub (continuous_const.mul (Complex.continuous_normSq.comp Complex.continuous_ofReal))).div_const _).sqrt
  have hval : footballMatchingSouthRadius k l C p = 0 := by
    unfold footballMatchingSouthRadius footballGaugeRadius
    rw [Complex.normSq_ofReal,← pow_two,hp2,mul_div_cancel₀ _ hlR.ne',sub_self,zero_div,Real.sqrt_zero]
  have hu : Tendsto (footballMatchingSouthRadius k l C) (𝓝[Ioo 0 p] p) (𝓝 0) := by
    rw [← hval]
    exact hc.continuousAt.continuousWithinAt
  have hS := (radialPrimitive_hasDeriv l k C 0 hl (by simpa using hC) le_rfl).continuousAt.tendsto.comp hu
  have hN : Tendsto (footballRadialPrimitive k l C) (𝓝[Ioo 0 p] p) (𝓝 D) :=
    (footballNorthPrimitive_tendsto_poleDistance k l C hk hl hC).mono_left
    (nhdsWithin_mono p (show Ioo 0 p ⊆ Iio p from Ioo_subset_Iio_self))
  have hlmt : Tendsto G (𝓝[Ioo 0 p] p) (𝓝 D) := by
    change Tendsto (fun t => footballRadialPrimitive k l C t +
      footballRadialPrimitive l k C (footballMatchingSouthRadius k l C t)) _ _
    simpa [Function.comp_def,show footballRadialPrimitive l k C 0 = 0 by
      simp [footballRadialPrimitive]] using hN.add hS
  letI : NeBot (𝓝[Ioo 0 p] p) := right_nhdsWithin_Ioo_neBot hp0
  have hcst : Tendsto G (𝓝[Ioo 0 p] p) (𝓝 (G r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm
  exact tendsto_nhds_unique hcst hlmt

/-- Every regular matched north/south split actually attains the global
finite-gauge path minimum, using exactly the genuinely glued V390 path. -/
theorem footballPolePath_everySplit_min (k l : ℕ) (C r : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hC : 0 < C) (hr : 0 < r) (hR : (l:ℝ)*r^2 < C) :
    IsLeast {L : ℝ | FootballFiniteGaugePath k l C hk hl
      (footballNorthPole k l C hk hC) (footballSouthPole k l C hl hC) L}
      (footballGluedPrimitive k l C r) := by
  have H := footballPolePath_glued k l C r hk hl hC hr hR
  have hD := footballGluedPrimitive_eq_poleDistance k l C r hk hl hC hr hR
  constructor
  · exact H
  · intro L hL
    rw [hD, footballPoleDistance_eq_cutoffSup k l C hk hl hC]
    apply csSup_le
    · have hp : 0 < footballPoleRadius l C := Real.sqrt_pos.mpr
        (div_pos hC (by exact_mod_cast hl))
      exact ⟨_,0,⟨le_rfl,hp⟩,rfl⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact footballPolePath_cutoff_lower k l C s L hk hl hC hs.1 hs.2 hL

#print axioms footballGluedPrimitive_hasDeriv_zero
#print axioms footballGluedPrimitive_eq_poleDistance
#print axioms footballPolePath_everySplit_min
end CannasHarness.Smooth.Ch24Football
