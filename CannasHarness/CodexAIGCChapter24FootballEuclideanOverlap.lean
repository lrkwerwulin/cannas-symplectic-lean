import CannasHarness.CodexAIGCChapter24FootballEuclideanGaugeMetric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Cannas §24.5 PDF158 b005–b006 and PDF159 b001. Exact changes of
horizontal inner product under a varying angle in the original action,
for the chosen real Euclidean product metric. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology

namespace CannasHarness.Smooth.Ch24Football

private abbrev act (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :=
  (footballAction k l).smul g z

private theorem dot_unit (g : Circle) (n : ℕ) (x y : ℂ) :
    realDot ((g : ℂ)^n*x) ((g : ℂ)^n*y) = realDot x y := by
  let b : ℂ := (g : ℂ)^n
  have hb : Complex.normSq b = 1 := by
    dsimp only [b]
    rw [map_pow,Circle.normSq_coe,one_pow]
  change realDot (b*x) (b*y) = realDot x y
  simp only [realDot,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hb ⊢
  linear_combination (x.re*y.re+x.im*y.im) * hb

theorem footballAction_preserves_realDot₂ (k l : ℕ) (g : Circle) (z v : ℂ × ℂ) :
    realDot₂ (act k l g z) (act k l g v) = realDot₂ z v := by
  exact congrArg₂ (·+·) (dot_unit g k z.1 v.1) (dot_unit g l z.2 v.2)

private theorem vertical_action (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :
    footballVertical k l (act k l g z) = act k l g (footballVertical k l z) := by
  apply Prod.ext
  · change (k : ℂ)*Complex.I*((g : ℂ)^k*z.1) = (g : ℂ)^k*((k : ℂ)*Complex.I*z.1)
    ring
  · change (l : ℂ)*Complex.I*((g : ℂ)^l*z.2) = (g : ℂ)^l*((l : ℂ)*Complex.I*z.2)
    ring

theorem footballHorizontal_action (k l : ℕ) (g : Circle) (z v : ℂ × ℂ) :
    footballHorizontal k l (act k l g z) (act k l g v) =
      act k l g (footballHorizontal k l z v) := by
  unfold footballHorizontal
  simp only [vertical_action,footballAction_preserves_realDot₂]
  let s := (realDot₂ v (footballVertical k l z) / realDot₂ (footballVertical k l z) (footballVertical k l z) : ℝ)
  apply Prod.ext
  · change (g : ℂ)^k*v.1 - (s : ℂ)*((g : ℂ)^k*(footballVertical k l z).1) =
      (g : ℂ)^k*(v.1 - (s : ℂ)*(footballVertical k l z).1)
    ring
  · change (g : ℂ)^l*v.2 - (s : ℂ)*((g : ℂ)^l*(footballVertical k l z).2) =
      (g : ℂ)^l*(v.2 - (s : ℂ)*(footballVertical k l z).2)
    ring

private theorem circle_exp_deriv_angle {x a : ℝ} {φ : ℝ → ℝ} (hφ : HasDerivAt φ a x) :
    HasDerivAt (fun t => (Circle.exp (φ t) : ℂ))
      ((a : ℂ)*Complex.I*(Circle.exp (φ x) : ℂ)) x := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hφ
  have h2 := (h1.mul_const Complex.I).cexp
  simpa only [Circle.coe_exp,Function.comp_apply,Complex.ofRealCLM_apply,mul_comm]
    using h2

private theorem pow_phase_deriv {x a : ℝ} {φ : ℝ → ℝ} (hφ : HasDerivAt φ a x) (n : ℕ) :
    HasDerivAt (fun t => ((Circle.exp (φ t) : ℂ)^n))
      ((a : ℂ)*(n : ℂ)*Complex.I*(Circle.exp (φ x) : ℂ)^n) x := by
  have h := (circle_exp_deriv_angle hφ).pow n
  by_cases hn : n = 0
  · subst n
    simp only [pow_zero,Nat.cast_zero,mul_zero,zero_mul]
    exact hasDerivAt_const _ _
  · have hn' : n-1+1=n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    have e : ((n : ℂ) * (Circle.exp (φ x) : ℂ)^(n-1) *
        ((a : ℂ)*Complex.I*(Circle.exp (φ x) : ℂ))) =
          (a : ℂ)*(n : ℂ)*Complex.I*(Circle.exp (φ x) : ℂ)^n := by
      calc
        _ = (a : ℂ)*(n : ℂ)*Complex.I*
          ((Circle.exp (φ x) : ℂ)^(n-1)*(Circle.exp (φ x) : ℂ)) := by ring
        _ = _ := by rw [← pow_succ,hn']
    rw [← e]
    exact h

/-- Derivative of the actual original action with a varying angle: the
extra term is precisely vertical, not a rotation artifact. -/
theorem footballAction_varying_deriv (k l : ℕ) {φ : ℝ → ℝ} {a x : ℝ}
    {p : ℝ → ℂ × ℂ} {v : ℂ × ℂ}
    (hφ : HasDerivAt φ a x) (hp : HasDerivAt p v x) :
    HasDerivAt (fun t => act k l (Circle.exp (φ t)) (p t))
      (act k l (Circle.exp (φ x)) v +
        a • footballVertical k l (act k l (Circle.exp (φ x)) (p x))) x := by
  let g := Circle.exp (φ x)
  have h1 := (pow_phase_deriv hφ k).mul hp.fst
  have h2 := (pow_phase_deriv hφ l).mul hp.snd
  have e1 : ((a : ℂ)*(k : ℂ)*Complex.I*(g : ℂ)^k)* (p x).1 + (g : ℂ)^k*v.1 =
      (act k l g v + a • footballVertical k l (act k l g (p x))).1 := by
    change ((a : ℂ)*(k : ℂ)*Complex.I*(g : ℂ)^k)*(p x).1+(g : ℂ)^k*v.1 =
      (g : ℂ)^k*v.1+(a : ℂ)*((k : ℂ)*Complex.I*((g : ℂ)^k*(p x).1))
    ring
  have e2 : ((a : ℂ)*(l : ℂ)*Complex.I*(g : ℂ)^l)* (p x).2 + (g : ℂ)^l*v.2 =
      (act k l g v + a • footballVertical k l (act k l g (p x))).2 := by
    change ((a : ℂ)*(l : ℂ)*Complex.I*(g : ℂ)^l)*(p x).2+(g : ℂ)^l*v.2 =
      (g : ℂ)^l*v.2+(a : ℂ)*((l : ℂ)*Complex.I*((g : ℂ)^l*(p x).2))
    ring
  rw [e1] at h1
  rw [e2] at h2
  exact h1.prodMk h2

/-- After projection, a differentiably varying phase contributes no change
to the native horizontal scalar product. -/
theorem footballHorizontal_varying_inner (k l : ℕ) (g : Circle) (z u v : ℂ × ℂ)
    (a b : ℝ)
    (hV : realDot₂ (footballVertical k l z) (footballVertical k l z) ≠ 0) :
    realDot₂
      (footballHorizontal k l (act k l g z)
        (act k l g u + a • footballVertical k l (act k l g z)))
      (footballHorizontal k l (act k l g z)
        (act k l g v + b • footballVertical k l (act k l g z))) =
    realDot₂ (footballHorizontal k l z u) (footballHorizontal k l z v) := by
  have hV' : realDot₂ (footballVertical k l (act k l g z))
      (footballVertical k l (act k l g z)) ≠ 0 := by
    rw [vertical_action,footballAction_preserves_realDot₂]
    exact hV
  rw [footballHorizontal_add_vertical k l _ _ _ hV',
    footballHorizontal_add_vertical k l _ _ _ hV',
    footballHorizontal_action,footballHorizontal_action,footballAction_preserves_realDot₂]

private theorem circle_negArg_mul (w : ℂ) :
    (Circle.exp (-w.arg) : ℂ) * w = (‖w‖ : ℂ) := by
  let g := Circle.exp w.arg
  have hw : (‖w‖ : ℂ) * (g : ℂ) = w := by
    simpa only [g,Circle.coe_exp] using Complex.norm_mul_exp_arg_mul_I w
  rw [Circle.exp_neg,Circle.coe_inv]
  change ((g : ℂ)⁻¹)*w = _
  calc
    _ = ((g : ℂ)⁻¹)*((‖w‖ : ℂ)*(g : ℂ)) := congrArg (((g : ℂ)⁻¹)*·) hw.symm
    _ = _ := by rw [mul_comm (‖w‖ : ℂ),← mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero g),one_mul]

private def phaseNormalized (w₀ w : ℂ) : ℂ := (Circle.exp (-w₀.arg) : ℂ) * w

/-- Real angle branch centered by the phase at a chosen nonzero point.
The use of the principal argument in the second term is harmless locally
because its input is positive real at the center. -/
def footballOverlapAngle (l : ℕ) (w₀ w : ℂ) : ℝ :=
  (-w₀.arg - (phaseNormalized w₀ w).arg) / l

theorem footballOverlapAngle_contDiffAt (l : ℕ) (w₀ : ℂ) (hw₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ⊤ (footballOverlapAngle l w₀) w₀ := by
  let f := phaseNormalized w₀
  have hfn : ContDiff ℝ ⊤ f := contDiff_const.mul contDiff_id
  have hp : f w₀ ∈ Complex.slitPlane := by
    change (Circle.exp (-w₀.arg) : ℂ) * w₀ ∈ _
    rw [circle_negArg_mul,Complex.ofReal_mem_slitPlane]
    exact norm_pos_iff.mpr hw₀
  have hlog : ContDiffAt ℝ ⊤ Complex.log (f w₀) :=
    ((analyticAt_clog hp).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hh := Complex.imCLM.contDiff.contDiffAt.comp w₀ (hlog.comp w₀ hfn.contDiffAt)
  have hh' : ContDiffAt ℝ ⊤ (fun w => (f w).arg) w₀ := by
    have he : (fun w => (f w).arg) = Complex.imCLM ∘ Complex.log ∘ f := by
      funext w
      exact (Complex.log_im (f w)).symm
    rw [he]
    exact hh
  exact (contDiffAt_const.sub hh').div_const _

theorem footballOverlapAngle_positive_phase (l : ℕ) (hl : 0 < l) (w₀ w : ℂ) :
    (Circle.exp (footballOverlapAngle l w₀ w) : ℂ)^l * w = (‖w‖ : ℂ) := by
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  let q := phaseNormalized w₀ w
  rw [← Circle.coe_pow,← Circle.exp_natCast_mul]
  unfold footballOverlapAngle
  rw [mul_div_cancel₀ _ hlR,sub_eq_add_neg,Circle.exp_add,Circle.coe_mul]
  rw [mul_comm ((Circle.exp (-w₀.arg) : Circle) : ℂ),mul_assoc]
  change (Circle.exp (-q.arg) : ℂ) * q = ‖w‖
  rw [circle_negArg_mul]
  congr 1
  unfold q phaseNormalized
  rw [norm_mul,Circle.norm_coe,one_mul]

/-- First coordinate of the actual phase-transformed north representative. -/
def footballOverlapMap (k l : ℕ) (C : ℝ) (w₀ w : ℂ) : ℂ :=
  (Circle.exp (footballOverlapAngle l w₀ w) : ℂ)^k *
    (footballGaugeRadius k l C w : ℂ)

theorem footballOverlapMap_matches_south (k l : ℕ) (C : ℝ) (w₀ w : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    footballOverlapMap k l C w₀ w ∈ footballGaugeDisk k C ∧
      footballSouthGauge k l C (footballOverlapMap k l C w₀ w) =
        act k l (Circle.exp (footballOverlapAngle l w₀ w)) (footballGauge k l C w) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  let u := footballOverlapMap k l C w₀ w
  have hρ : (footballGaugeRadius k l C w)^2 =
      (C-(l : ℝ)*Complex.normSq w)/k :=
    Real.sq_sqrt (div_nonneg (sub_pos.mpr hw).le hkR.le)
  have hu : Complex.normSq u = (footballGaugeRadius k l C w)^2 := by
    unfold u footballOverlapMap
    rw [map_mul,map_pow,Circle.normSq_coe,one_pow,one_mul,Complex.normSq_ofReal,pow_two]
  have hheight : C - (k : ℝ)*Complex.normSq u = (l : ℝ)*Complex.normSq w := by
    rw [hu,hρ,mul_div_cancel₀ _ hkR.ne']
    ring
  refine ⟨?_, Prod.ext rfl ?_⟩
  · change (k : ℝ)*Complex.normSq u < C
    exact sub_pos.mp (hheight ▸ mul_pos hlR (Complex.normSq_pos.mpr hn))
  · change (footballGaugeRadius l k C u : ℂ) =
      (Circle.exp (footballOverlapAngle l w₀ w) : ℂ)^l*w
    rw [footballOverlapAngle_positive_phase l hl]
    unfold footballGaugeRadius
    rw [hheight,mul_div_cancel_left₀ _ hlR.ne',Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

private theorem footballGauge_contDiffAt (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    ContDiffAt ℝ ⊤ (footballGauge k l C) w := by
  have hρ := (footballGaugeRadius_contDiffOn k l C hk).contDiffAt
    ((footballGaugeDisk_isOpen l C).mem_nhds hw)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w hρ).prodMk contDiffAt_id

theorem footballOverlapMap_contDiffAt (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    ContDiffAt ℝ ⊤ (footballOverlapMap k l C w) w := by
  have hφ := footballOverlapAngle_contDiffAt l w hn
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
metric, for the actual local branch centered at the indicated point. -/
theorem footballOverlap_bilinear_pullback (k l : ℕ) (C : ℝ) (w u v : ℂ)
    (hk : 0 < k) (hl : 0 < l) (hw : w ∈ footballGaugeDisk l C) (hn : w ≠ 0) :
    let T := footballOverlapMap k l C w
    let J := fderiv ℝ T w
    footballGaugeBilinear l k C (T w) (J u) (J v) =
      footballGaugeBilinear k l C w u v := by
  let T := footballOverlapMap k l C w
  let J := fderiv ℝ T w
  let g := Circle.exp (footballOverlapAngle l w w)
  let z := footballGauge k l C w
  let L := footballGaugeLift k l (footballGaugeRadius k l C w) w
  let S := fun a => (footballGaugeLift l k (footballGaugeRadius l k C (T w)) (T w) a).swap
  have hSouth := footballOverlapMap_matches_south k l C w w hk hl hw hn
  have hD : ContDiffAt ℝ ⊤ T w := footballOverlapMap_contDiffAt k l C w hk hw hn
  have hα := footballOverlapAngle_contDiffAt l w hn
  have E (a : ℂ) : ∃ A : ℝ,
      S (J a) = act k l g (L a) + A • footballVertical k l (act k l g z) := by
    let line := fun t : ℝ => w+t • a
    have hline0 : line 0 = w := by simp [line]
    have hline : HasDerivAt line a 0 := line_deriv w a
    have hT0 : (T ∘ line) 0 = T w := congrArg T hline0
    have hF : HasFDerivAt T J (line 0) := by
      rw [hline0]
      exact (hD.differentiableAt (by simp)).hasFDerivAt
    have hαF : HasFDerivAt (footballOverlapAngle l w)
        (fderiv ℝ (footballOverlapAngle l w) w) (line 0) := by
      rw [hline0]
      exact (hα.differentiableAt (by simp)).hasFDerivAt
    let A := fderiv ℝ (footballOverlapAngle l w) w a
    have hαD : HasDerivAt (footballOverlapAngle l w ∘ line) A 0 :=
      hαF.comp_hasDerivAt 0 hline
    have hp : HasDerivAt (fun t => footballGauge k l C (line t)) (L a) 0 :=
      footballGauge_deriv k l C w a hk hw
    have hrot := footballAction_varying_deriv k l hαD hp
    have hs := south_curve_deriv k l C (T w) (J a) hl hSouth.1
      (hF.comp_hasDerivAt 0 hline) hT0
    have he : (fun t => footballSouthGauge k l C ((T ∘ line) t)) =ᶠ[𝓝 (0:ℝ)]
        (fun t => act k l (Circle.exp ((footballOverlapAngle l w ∘ line) t))
          (footballGauge k l C (line t))) := by
      have ho : IsOpen (footballGaugeDisk l C ∩ {z : ℂ | z ≠ 0}) :=
        (footballGaugeDisk_isOpen l C).inter isOpen_ne
      have hb : line 0 ∈ footballGaugeDisk l C ∩ {z : ℂ | z ≠ 0} := by
        rw [hline0]
        exact ⟨hw,hn⟩
      filter_upwards [hline.continuousAt.eventually (ho.mem_nhds hb)] with t ht
      exact (footballOverlapMap_matches_south k l C w (line t) hk hl ht.1 ht.2).2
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

#print axioms footballOverlapMap_contDiffAt
#print axioms footballOverlap_bilinear_pullback
#print axioms footballOverlapAngle_contDiffAt
#print axioms footballOverlapAngle_positive_phase
#print axioms footballOverlapMap_matches_south
#print axioms footballAction_preserves_realDot₂
#print axioms footballHorizontal_action
#print axioms footballAction_varying_deriv
#print axioms footballHorizontal_varying_inner
end CannasHarness.Smooth.Ch24Football
