import CannasHarness.CodexAIGCChapter24FootballGaugeCharts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter Topology
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)
namespace CannasHarness.Smooth.Ch24Football
private abbrev act (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :=
  (footballAction k l).smul g z

private theorem footballGauge_contDiffAt (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    ContDiffAt ℝ ⊤ (footballGauge k l C) w := by
  have hρ := (footballGaugeRadius_contDiffOn k l C hk).contDiffAt
    ((footballGaugeDisk_isOpen l C).mem_nhds hw)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w hρ).prodMk contDiffAt_id

private theorem fixedMap_contDiffAt (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C)
    (hφ : ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w) :
    ContDiffAt ℝ ⊤ (footballOverlapMap k l C w₀) w := by
  have hφC := Complex.ofRealCLM.contDiff.contDiffAt.comp w hφ
  have hI : ContDiffAt ℝ ⊤ (fun _ : ℂ => Complex.I) w := contDiffAt_const
  have hExp := (hφC.mul hI).cexp
  have hρ := (footballGaugeRadius_contDiffOn k l C hk).contDiffAt
    ((footballGaugeDisk_isOpen l C).mem_nhds hw)
  have hρC := Complex.ofRealCLM.contDiff.contDiffAt.comp w hρ
  exact (hExp.pow k).mul hρC

private theorem line_deriv (w u : ℂ) : HasDerivAt (fun t : ℝ => w+t • u) u 0 := by
  change HasDerivAt ((fun _ : ℝ => w) + fun t => t • u) u 0
  simpa only [id_eq,zero_add,one_smul] using (hasDerivAt_const (0 : ℝ) w).add
    ((hasDerivAt_id (0 : ℝ)).smul_const u)

private theorem south_line_deriv (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hl : 0 < l) (hw : w ∈ footballGaugeDisk k C) :
    HasDerivAt (fun t : ℝ => footballSouthGauge k l C (w+t • u))
      (footballGaugeLift l k (footballGaugeRadius l k C w) w u).swap 0 := by
  let sw := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  exact sw.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (footballGauge_deriv l k C w u hl hw)

private theorem south_curve_deriv (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hl : 0 < l) (hw : w ∈ footballGaugeDisk k C) {p : ℝ → ℂ}
    (hp : HasDerivAt p u 0) (hp0 : p 0 = w) :
    HasDerivAt (fun t => footballSouthGauge k l C (p t))
      (footballGaugeLift l k (footballGaugeRadius l k C w) w u).swap 0 := by
  let sw := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hs : ContDiffAt ℝ ⊤ (footballSouthGauge k l C) w :=
    sw.toContinuousLinearMap.contDiff.contDiffAt.comp w (footballGauge_contDiffAt l k C w hl hw)
  have hf := (hs.differentiableAt (by simp)).hasFDerivAt
  have hfLineZ : HasFDerivAt (footballSouthGauge k l C)
      (fderiv ℝ (footballSouthGauge k l C) w) ((fun t : ℝ => w+t • u) 0) := by
    simpa only [zero_smul,add_zero] using hf
  have hLine : HasDerivAt (fun t : ℝ => footballSouthGauge k l C (w+t • u))
      (fderiv ℝ (footballSouthGauge k l C) w u) 0 := by
    have ht := hfLineZ.comp_hasDerivAt (f := fun t : ℝ => w+t • u) 0 (line_deriv w u)
    exact ht
  have hEq := hLine.unique (south_line_deriv k l C w u hl hw)
  have hfZ : HasFDerivAt (footballSouthGauge k l C)
      (fderiv ℝ (footballSouthGauge k l C) w) (p 0) := by rwa [hp0]
  have h := hfZ.comp_hasDerivAt 0 hp
  rw [hEq] at h
  exact h

private theorem north_vertical_ne (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    let V := footballVertical k l (footballGauge k l C w)
    realDot₂ V V ≠ 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ := (footballGauge_on_level k l C w hk hw).1
  unfold footballVertical footballGauge realDot₂ realDot
  simp [Complex.mul_re,Complex.mul_im]
  apply ne_of_gt
  have hp : 0 < (k : ℝ) * footballGaugeRadius k l C w := mul_pos hkR hρ
  exact add_pos_of_pos_of_nonneg (mul_pos hp hp)
    (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- Exact overlap pullback of the chosen ambient Euclidean horizontal
metric, for one fixed branch at every point where its phase is smooth. -/
theorem footballOverlap_fixed_bilinear_pullback (k l : ℕ) (C : ℝ) (w₀ w u v : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0)
    (hα : ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w) :
    let T := footballOverlapMap k l C w₀
    let J := fderiv ℝ T w
    footballGaugeBilinear l k C (T w) (J u) (J v) =
      footballGaugeBilinear k l C w u v := by
  let T := footballOverlapMap k l C w₀
  let J := fderiv ℝ T w
  let g := Circle.exp (footballOverlapAngle l w₀ w)
  let z := footballGauge k l C w
  let L := footballGaugeLift k l (footballGaugeRadius k l C w) w
  let S := fun a => (footballGaugeLift l k (footballGaugeRadius l k C (T w)) (T w) a).swap
  have hSouth := footballOverlapMap_matches_south k l C w₀ w hk hl hw hn
  have hD : ContDiffAt ℝ ⊤ T w := fixedMap_contDiffAt k l C w₀ w hk hw hα
  have E (a : ℂ) : ∃ A : ℝ,
      S (J a) = act k l g (L a) + A • footballVertical k l (act k l g z) := by
    let line := fun t : ℝ => w+t • a
    have hline0 : line 0 = w := by simp [line]
    have hline : HasDerivAt line a 0 := line_deriv w a
    have hT0 : (T ∘ line) 0 = T w := congrArg T hline0
    have hF : HasFDerivAt T J (line 0) := by
      rw [hline0]
      exact (hD.differentiableAt (by simp)).hasFDerivAt
    have hαF : HasFDerivAt (footballOverlapAngle l w₀)
        (fderiv ℝ (footballOverlapAngle l w₀) w) (line 0) := by
      rw [hline0]
      exact (hα.differentiableAt (by simp)).hasFDerivAt
    let A := fderiv ℝ (footballOverlapAngle l w₀) w a
    have hαD : HasDerivAt (footballOverlapAngle l w₀ ∘ line) A 0 :=
      hαF.comp_hasDerivAt 0 hline
    have hp : HasDerivAt (fun t => footballGauge k l C (line t)) (L a) 0 :=
      footballGauge_deriv k l C w a hk hw
    have hrot := footballAction_varying_deriv k l hαD hp
    have hs := south_curve_deriv k l C (T w) (J a) hl hSouth.1
      (hF.comp_hasDerivAt 0 hline) hT0
    have he : (fun t => footballSouthGauge k l C ((T ∘ line) t)) =ᶠ[𝓝 (0:ℝ)]
        (fun t => act k l (Circle.exp ((footballOverlapAngle l w₀ ∘ line) t))
          (footballGauge k l C (line t))) := by
      have ho : IsOpen (footballGaugeDisk l C ∩ {z : ℂ | z ≠ 0}) :=
        (footballGaugeDisk_isOpen l C).inter isOpen_ne
      have hb : line 0 ∈ footballGaugeDisk l C ∩ {z : ℂ | z ≠ 0} := by
        rw [hline0]
        exact ⟨hw,hn⟩
      filter_upwards [hline.continuousAt.eventually (ho.mem_nhds hb)] with t ht
      exact (footballOverlapMap_matches_south k l C w₀ (line t) hk hl ht.1 ht.2).2
    have hv := hs.unique (hrot.congr_of_eventuallyEq he)
    refine ⟨A,?_⟩
    simpa only [Function.comp_apply,hline0] using hv
  obtain ⟨a,ha⟩ := E u
  obtain ⟨b,hb⟩ := E v
  change footballGaugeBilinear l k C (T w) (J u) (J v) = _
  rw [footballSouthGaugeBilinear_horizontal k l C (T w) (J u) (J v) hl hSouth.1]
  change realDot₂ (footballHorizontal k l (footballSouthGauge k l C (T w)) (S (J u)))
    (footballHorizontal k l (footballSouthGauge k l C (T w)) (S (J v))) = _
  rw [hSouth.2,ha,hb, footballHorizontal_varying_inner k l g z (L u) (L v) a b
    (north_vertical_ne k l C w hk hw)]
  exact (footballGaugeBilinear_horizontal k l C w u v hk hw).symm

/-- Positivity of the actual north horizontal metric rules out a nonzero
kernel of the local phase branch differential. -/
theorem footballOverlap_fixed_fderiv_injective (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0)
    (hα : ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w) :
    Function.Injective (fderiv ℝ (footballOverlapMap k l C w₀) w) := by
  let T := footballOverlapMap k l C w₀
  let J := fderiv ℝ T w
  change Function.Injective J
  apply (J : ℂ →ₗ[ℝ] ℂ).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hne
  have hp := footballGaugeBilinear_pos k l C w u hk hw hne
  have h := footballOverlap_fixed_bilinear_pullback k l C w₀ w u u hk hl hw hn hα
  change footballGaugeBilinear l k C (T w) (J u) (J u) = _ at h
  change J u = 0 at hu
  rw [hu, ← footballGaugeBilinForm_apply] at h
  simp at h
  linarith

def footballOverlapFixedDerivativeEquiv (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0)
    (hα : ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w) :
    ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofBijective
    (fderiv ℝ (footballOverlapMap k l C w₀) w)
    (LinearMap.ker_eq_bot.mpr (footballOverlap_fixed_fderiv_injective k l C w₀ w hk hl hw hn hα))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (footballOverlap_fixed_fderiv_injective k l C w₀ w hk hl hw hn hα)))

theorem footballOverlapFixedDerivativeEquiv_hasFDerivAt (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0)
    (hα : ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w) :
    HasFDerivAt (footballOverlapMap k l C w₀)
      (footballOverlapFixedDerivativeEquiv k l C w₀ w hk hl hw hn hα : ℂ →L[ℝ] ℂ) w :=
  ((fixedMap_contDiffAt k l C w₀ w hk hw hα).differentiableAt (by simp)).hasFDerivAt

theorem footballOverlap_fderiv_injective (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    Function.Injective (fderiv ℝ (footballOverlapMap k l C w) w) := by
  let T := footballOverlapMap k l C w
  let J := fderiv ℝ T w
  change Function.Injective J
  apply (J : ℂ →ₗ[ℝ] ℂ).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hne
  have hp := footballGaugeBilinear_pos k l C w u hk hw hne
  have h := footballOverlap_bilinear_pullback k l C w u u hk hl hw hn
  change footballGaugeBilinear l k C (T w) (J u) (J u) = _ at h
  change J u = 0 at hu
  rw [hu, ← footballGaugeBilinForm_apply] at h
  simp at h
  linarith

def footballOverlapDerivativeEquiv (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofBijective
    (fderiv ℝ (footballOverlapMap k l C w) w)
    (LinearMap.ker_eq_bot.mpr (footballOverlap_fderiv_injective k l C w hk hl hw hn))
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (footballOverlap_fderiv_injective k l C w hk hl hw hn)))

theorem footballOverlapDerivativeEquiv_hasFDerivAt (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    HasFDerivAt (footballOverlapMap k l C w)
      (footballOverlapDerivativeEquiv k l C w hk hl hw hn : ℂ →L[ℝ] ℂ) w :=
  ((footballOverlapMap_contDiffAt k l C w hk hw hn).differentiableAt (by simp)).hasFDerivAt

theorem footballOverlapMap_ne_zero (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    footballOverlapMap k l C w₀ w ≠ 0 := by
  have hp : 0 < footballGaugeRadius k l C w := (footballGauge_on_level k l C w hk hw).1
  unfold footballOverlapMap
  exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero _)) (by exact_mod_cast hp.ne')

/-- Fixed-center phase branch preserves the actual weighted-circle class
at every point of the punctured north gauge disk. -/
theorem footballOverlap_gaugeClass_eq (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    let hu := (footballOverlapMap_matches_south k l C w₀ w hk hl hw hn).1
    footballQ_mk k l C ((footballLevelSwap k l C).symm
      (footballNorthGaugeLevel l k C hl ⟨footballOverlapMap k l C w₀ w, hu⟩)) =
      footballQ_mk k l C (footballNorthGaugeLevel k l C hk ⟨w,hw⟩) := by
  dsimp only
  letI := footballLevelAction k l (-C/2)
  apply Quotient.sound
  change MulAction.orbitRel Circle (FootballLevel k l (-C/2)) _ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  refine ⟨Circle.exp (footballOverlapAngle l w₀ w), Subtype.ext ?_⟩
  exact (footballOverlapMap_matches_south k l C w₀ w hk hl hw hn).2.symm

/-- Actual smooth local inverse of the representative transition, with
punctured gauge disk domains; inverse and forward are smooth at their centers. -/
theorem footballOverlap_localSmoothInverse (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      (e : ℂ → ℂ) = footballOverlapMap k l C w ∧
      w ∈ e.source ∧
      e.source ⊆ footballGaugeDisk l C ∩ {0}ᶜ ∧
      e.target ⊆ footballGaugeDisk k C ∩ {0}ᶜ ∧
      ContDiffOn ℝ ⊤ e e.source ∧ ContDiffOn ℝ ⊤ e.symm e.target ∧
      (∀ x ∈ e.source, ∀ u v : ℂ,
        footballGaugeBilinear l k C (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) =
          footballGaugeBilinear k l C x u v) ∧
      (∀ y ∈ e.target, ∀ u v : ℂ,
        footballGaugeBilinear k l C (e.symm y) (fderiv ℝ e.symm y u) (fderiv ℝ e.symm y v) =
          footballGaugeBilinear l k C y u v) := by
  let T := footballOverlapMap k l C w
  have hD := footballOverlapMap_contDiffAt k l C w hk hw hn
  have hJ := footballOverlapDerivativeEquiv_hasFDerivAt k l C w hk hl hw hn
  have h0 : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hD.toOpenPartialHomeomorph T hJ h0
  obtain ⟨U,hU,hUopen,hwU⟩ := mem_nhds_iff.mp
    ((footballOverlapAngle_contDiffAt l w hn).eventually (by simp))
  let A := footballGaugeDisk l C ∩ ({0} : Set ℂ)ᶜ ∩ U
  have hA : IsOpen A := ((footballGaugeDisk_isOpen l C).inter isClosed_singleton.isOpen_compl).inter hUopen
  let E := e.restrOpen A hA
  have hE : E.source = e.source ∩ A := e.restrOpen_source A hA
  have hm : w ∈ E.source := by
    rw [hE]
    exact ⟨hD.mem_toOpenPartialHomeomorph_source hJ h0, ⟨hw, hn⟩, hwU⟩
  have facts (x : ℂ) (hx : x ∈ E.source) :
      x ∈ footballGaugeDisk l C ∧ x ≠ 0 ∧ ContDiffAt ℝ ⊤ (footballOverlapAngle l w) x := by
    rw [hE] at hx
    exact ⟨hx.2.1.1,hx.2.1.2,hU hx.2.2⟩
  refine ⟨E,rfl,hm,fun x hx => ⟨(facts x hx).1,(facts x hx).2.1⟩,?_,?_,?_,?_,?_⟩
  · intro v hv
    have hv' := E.map_target hv
    obtain ⟨hw',hn',_⟩ := facts _ hv'
    have hei : T (E.symm v) = v := E.right_inv hv
    rw [← hei]
    exact ⟨(footballOverlapMap_matches_south k l C w _ hk hl hw' hn').1,
      footballOverlapMap_ne_zero k l C w _ hk hw'⟩
  · intro x hx
    obtain ⟨hxD, _, hφ⟩ := facts x hx
    exact (fixedMap_contDiffAt k l C w x hk hxD hφ).contDiffWithinAt
  · intro y hy
    obtain ⟨hyD, hyN, hφ⟩ := facts _ (E.map_target hy)
    exact (E.contDiffAt_symm hy
      (footballOverlapFixedDerivativeEquiv_hasFDerivAt k l C w _ hk hl hyD hyN hφ)
      (fixedMap_contDiffAt k l C w _ hk hyD hφ)).contDiffWithinAt
  · intro x hx u v
    obtain ⟨hxD,hxN,hφ⟩ := facts x hx
    exact footballOverlap_fixed_bilinear_pullback k l C w x u v hk hl hxD hxN hφ
  · intro y hy u v
    obtain ⟨hyD,hyN,hφ⟩ := facts _ (E.map_target hy)
    let J := footballOverlapFixedDerivativeEquiv k l C w (E.symm y) hk hl hyD hyN hφ
    have hF : HasFDerivAt E (J : ℂ →L[ℝ] ℂ) (E.symm y) :=
      footballOverlapFixedDerivativeEquiv_hasFDerivAt k l C w _ hk hl hyD hyN hφ
    have hInv : HasFDerivAt E.symm (J.symm : ℂ →L[ℝ] ℂ) y := E.hasFDerivAt_symm hy hF
    have h := footballOverlap_fixed_bilinear_pullback k l C w (E.symm y)
      (J.symm u) (J.symm v) hk hl hyD hyN hφ
    change footballGaugeBilinear l k C (E (E.symm y))
      (fderiv ℝ E (E.symm y) (J.symm u)) (fderiv ℝ E (E.symm y) (J.symm v)) = _ at h
    rw [hInv.fderiv]
    rw [hF.fderiv, E.right_inv hy] at h
    simpa using h.symm

/-- The two V381 quotient chart maps have exactly the same orbit value on
representatives related by the fixed-center branch. -/
theorem footballOverlap_chart_values_eq (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hc : 0 < C) (hkl : k.Coprime l)
    (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    let hu := (footballOverlapMap_matches_south k l C w₀ w hk hl hw hn).1
    letI := footballGaugeResidualAction k l C
    let n := (footballNorthDiskHomeomorphOrbitOpen k l C hk hl hc hkl
      (Quotient.mk (MulAction.orbitRel (circleRoots k) (footballGaugeDisk l C)) ⟨w, hw⟩)).val
    letI := footballGaugeResidualAction l k C
    let s := (footballSouthDiskHomeomorphOrbitOpen k l C hk hl hc hkl
      (Quotient.mk (MulAction.orbitRel (circleRoots l) (footballGaugeDisk k C))
        ⟨footballOverlapMap k l C w₀ w, hu⟩)).val
    s = n := by
  dsimp only
  rw [footballSouthDiskHomeomorphOrbitOpen_mk,footballNorthDiskHomeomorphOrbitOpen_mk]
  exact footballOverlap_gaugeClass_eq k l C w₀ w hk hl hw hn

#print axioms footballOverlap_fixed_bilinear_pullback
#print axioms footballOverlap_fixed_fderiv_injective
#print axioms footballOverlapFixedDerivativeEquiv_hasFDerivAt
#print axioms footballOverlap_fderiv_injective
#print axioms footballOverlapDerivativeEquiv
#print axioms footballOverlapDerivativeEquiv_hasFDerivAt
#print axioms footballOverlapMap_ne_zero
#print axioms footballOverlap_gaugeClass_eq
#print axioms footballOverlap_localSmoothInverse
#print axioms footballOverlap_chart_values_eq

end CannasHarness.Smooth.Ch24Football
