import CannasHarness.CodexAIGCChapter24WeightedCircleSouthDisk
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch24WeightedCircle

abbrev NorthOverlap (ξ : ℝ) : Set ℂ :=
  {w | Complex.normSq w < -2 * ξ ∧ w ≠ 0}

abbrev SouthOverlap (k : ℕ) (ξ : ℝ) : Set ℂ :=
  {w | (k : ℝ) * Complex.normSq w < -2 * ξ ∧ w ≠ 0}

private theorem posK (k : ℕ) (hk : 2 ≤ k) : (0 : ℝ) < k := by
  exact_mod_cast (show 0 < k by omega)

private theorem normSq_sqrt_cast (r : ℝ) (hr : 0 ≤ r) :
    Complex.normSq (Real.sqrt r : ℂ) = r := by
  rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr]

private theorem northToSouth_normSq (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    {w : ℂ} (hw : w ∈ NorthOverlap ξ) :
    Complex.normSq (northToSouthFormula k ξ w) = (-2 * ξ - Complex.normSq w) / k := by
  have h := Complex.normSq_pos.mpr hw.2
  have hr := (div_nonneg (sub_nonneg.mpr hw.1.le) (posK k hk).le)
  unfold northToSouthFormula sliceRadius
  rw [map_div₀, map_mul, map_pow, map_pow, Complex.normSq_conj,
    normSq_sqrt_cast _ h.le, normSq_sqrt_cast _ hr,
    mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne')]

theorem northToSouth_mem_southOverlap (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    {w : ℂ} (hw : w ∈ NorthOverlap ξ) :
    northToSouthFormula k ξ w ∈ SouthOverlap k ξ := by
  have h := northToSouth_normSq k hk ξ hw
  have h0 := posK k hk
  constructor
  · rw [h, mul_comm (k : ℝ), div_mul_cancel₀ _ h0.ne']
    linarith [Complex.normSq_pos.mpr hw.2]
  · apply Complex.normSq_pos.mp
    rw [h]
    exact div_pos (sub_pos.mpr hw.1) h0

/-- Radial rescaling that inverts the radial part of the transition and
leaves its complex phase unchanged. -/
private def liftPower (k : ℕ) (ξ : ℝ) (y : ℂ) : ℂ :=
  y * (Real.sqrt (-2 * ξ - (k : ℝ) * Complex.normSq y) : ℂ)^k /
    (Real.sqrt (Complex.normSq y) : ℂ)

private theorem liftPower_comp (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) {w : ℂ}
    (hw : w ∈ NorthOverlap ξ) :
    liftPower k ξ (northToSouthFormula k ξ w) = (starRingEnd ℂ w)^k := by
  have h0 := posK k hk
  have hn := northToSouth_normSq k hk ξ hw
  have hs : -2 * ξ - (k : ℝ) * Complex.normSq (northToSouthFormula k ξ w) =
      Complex.normSq w := by
    rw [hn, mul_comm (k : ℝ), div_mul_cancel₀ _ h0.ne']
    ring
  have h1 : (Real.sqrt (Complex.normSq w) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hw.2)).ne'
  have h2 : (Real.sqrt ((-2 * ξ - Complex.normSq w) / k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hw.1) h0)).ne'
  unfold liftPower
  rw [hs, hn, northToSouthFormula, sliceRadius, div_mul_cancel₀ _ (pow_ne_zero _ h1)]
  exact mul_div_cancel_left₀ _ h2

private theorem liftPower_normSq (k : ℕ) (ξ : ℝ) {y : ℂ}
    (hy : y ∈ SouthOverlap k ξ) :
    Complex.normSq (liftPower k ξ y) = (-2 * ξ - (k : ℝ) * Complex.normSq y)^k := by
  have p := Complex.normSq_pos.mpr hy.2
  unfold liftPower
  rw [map_div₀, map_mul, map_pow, normSq_sqrt_cast _ (sub_pos.mpr hy.1).le,
    normSq_sqrt_cast _ p.le, mul_comm (Complex.normSq y), mul_div_cancel_right₀ _ p.ne']

private theorem liftPower_injOn (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) :
    Set.InjOn (liftPower k ξ) (SouthOverlap k ξ) := by
  intro x hx y hy h
  have e := congrArg Complex.normSq h
  rw [liftPower_normSq k ξ hx, liftPower_normSq k ξ hy] at e
  have he := (pow_left_inj₀ (sub_pos.mpr hx.1).le (sub_pos.mpr hy.1).le
    (show k ≠ 0 by omega)).mp e
  have hz : Complex.normSq x = Complex.normSq y := by
    nlinarith [posK k hk]
  have d : (Real.sqrt (Complex.normSq y) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hy.2)).ne'
  have c : (Real.sqrt (-2 * ξ - (k : ℝ) * Complex.normSq y) : ℂ)^k ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hy.1)).ne')
  unfold liftPower at h
  rw [hz] at h
  exact mul_right_cancel₀ c ((div_left_inj' d).mp h)

private theorem liftPower_contDiffAt (k : ℕ) (ξ : ℝ) {y : ℂ}
    (hy : y ∈ SouthOverlap k ξ) :
    ContDiffAt ℝ ⊤ (liftPower k ξ) y := by
  have hns : ContDiff ℝ ⊤ (fun w : ℂ => Complex.normSq w) := by
    simp_rw [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hc : ContDiffAt ℝ ⊤ (fun w : ℂ => Real.sqrt (-2 * ξ - (k : ℝ) * Complex.normSq w)) y :=
    ((contDiff_const.sub (contDiff_const.mul hns)).contDiffAt.sqrt (sub_pos.mpr hy.1).ne')
  have hp := Complex.normSq_pos.mpr hy.2
  have hs : ContDiffAt ℝ ⊤ (fun w : ℂ => (Real.sqrt (Complex.normSq w))⁻¹) y :=
    (hns.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  have hcc : ContDiffAt ℝ ⊤ (fun w : ℂ => (Real.sqrt (-2 * ξ - (k : ℝ) * Complex.normSq w) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y hc
  have hsc : ContDiffAt ℝ ⊤ (fun w : ℂ => ((Real.sqrt (Complex.normSq w))⁻¹ : ℝ)) y := hs
  have hsc' : ContDiffAt ℝ ⊤ (fun w : ℂ => (((Real.sqrt (Complex.normSq w))⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y hsc
  change ContDiffAt ℝ ⊤ (fun w : ℂ => w *
    (Real.sqrt (-2 * ξ - (k : ℝ) * Complex.normSq w) : ℂ)^k /
      (Real.sqrt (Complex.normSq w) : ℂ)) y
  simpa only [div_eq_mul_inv, Complex.ofReal_inv, id_eq] using
    ((contDiffAt_id.mul (hcc.pow k)).mul hsc')

theorem isOpen_northOverlap (ξ : ℝ) : IsOpen (NorthOverlap ξ) :=
  (isOpen_lt Complex.continuous_normSq continuous_const).inter isOpen_ne

theorem isOpen_southOverlap (k : ℕ) (ξ : ℝ) : IsOpen (SouthOverlap k ξ) :=
  (isOpen_lt (continuous_const.mul Complex.continuous_normSq) continuous_const).inter isOpen_ne

/-- At every lift of an overlap point, the literal north-to-south map
admits a smooth local inverse through that lift. Filter equalities take
place on neighborhoods of the indicated points in the ambient ℂ. -/
theorem northToSouth_exists_smooth_localInverse (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ)
    {a : ℂ} (ha : a ∈ NorthOverlap ξ) :
    ∃ g : ℂ → ℂ,
      g (northToSouthFormula k ξ a) = a ∧
      ContDiffAt ℝ ⊤ g (northToSouthFormula k ξ a) ∧
      (∀ᶠ w in 𝓝 a, w ∈ NorthOverlap ξ ∧
        g (northToSouthFormula k ξ w) = w) ∧
      (∀ᶠ y in 𝓝 (northToSouthFormula k ξ a),
        y ∈ SouthOverlap k ξ ∧ g y ∈ NorthOverlap ξ ∧
        northToSouthFormula k ξ (g y) = y) := by
  let f := northToSouthFormula k ξ
  let p := fun z : ℂ => z ^ k
  let ca := starRingEnd ℂ a
  have hpd : ContDiffAt ℂ ⊤ p ca := (contDiff_id.pow k).contDiffAt
  have hd := (hasDerivAt_pow k ca).hasFDerivAt
  have hc : (k : ℂ) * ca ^ (k - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ ((map_ne_zero (starRingEnd ℂ)).mpr ha.2))
  let e := ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 ((k : ℂ) * ca ^ (k - 1)) hc)
  have hde : HasFDerivAt p (e : ℂ →L[ℂ] ℂ) ca := hd
  let E := hpd.toOpenPartialHomeomorph p hde (by simp)
  let G := hpd.localInverse hde (by simp)
  have hG : ContDiffAt ℝ ⊤ G (p ca) :=
    ((hpd.to_localInverse hde (by simp)).analyticAt.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hGleft : ∀ᶠ z in 𝓝 ca, G (p z) = z :=
    E.eventually_left_inverse (hpd.mem_toOpenPartialHomeomorph_source hde (by simp))
  have hGright : ∀ᶠ z in 𝓝 (p ca), p (G z) = z :=
    E.eventually_right_inverse' (hpd.mem_toOpenPartialHomeomorph_source hde (by simp))
  let B := liftPower k ξ
  let g := fun y => starRingEnd ℂ (G (B y))
  have haS : f a ∈ SouthOverlap k ξ := northToSouth_mem_southOverlap k hk ξ ha
  have hBa : B (f a) = p ca := liftPower_comp k hk ξ ha
  have hB : ContDiffAt ℝ ⊤ B (f a) := liftPower_contDiffAt k ξ haS
  have hg : ContDiffAt ℝ ⊤ g (f a) := by
    have hG' : ContDiffAt ℝ ⊤ G (B (f a)) := by rw [hBa]; exact hG
    exact Complex.conjCLE.contDiff.contDiffAt.comp (f a) (hG'.comp (f a) hB)
  have hag : g (f a) = a := by
    change starRingEnd ℂ (G (B (f a))) = a
    rw [hBa, hGleft.self_of_nhds]
    exact star_star a
  have hleft : ∀ᶠ w in 𝓝 a, w ∈ NorthOverlap ξ ∧ g (f w) = w := by
    have ht : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝 a) (𝓝 ca) :=
      Complex.continuous_conj.continuousAt
    filter_upwards [(isOpen_northOverlap ξ).mem_nhds ha, ht.eventually hGleft] with w hw he
    refine ⟨hw, ?_⟩
    change starRingEnd ℂ (G (B (f w))) = w
    have hBw : B (f w) = (starRingEnd ℂ w)^k := liftPower_comp k hk ξ hw
    rw [hBw]
    change G ((starRingEnd ℂ w)^k) = starRingEnd ℂ w at he
    rw [he]
    exact star_star w
  have hright : ∀ᶠ y in 𝓝 (f a), y ∈ SouthOverlap k ξ ∧ g y ∈ NorthOverlap ξ ∧ f (g y) = y := by
    have ht : Tendsto B (𝓝 (f a)) (𝓝 (p ca)) := by
      rw [← hBa]
      exact hB.continuousAt
    have hgt : Tendsto g (𝓝 (f a)) (𝓝 a) := by
      have hgt0 : Tendsto g (𝓝 (f a)) (𝓝 (g (f a))) := hg.continuousAt
      simpa only [hag] using hgt0
    filter_upwards [(isOpen_southOverlap k ξ).mem_nhds haS,
      hgt.eventually ((isOpen_northOverlap ξ).mem_nhds ha), ht.eventually hGright] with y hy hgy hp
    refine ⟨hy, hgy, (liftPower_injOn k hk ξ) (northToSouth_mem_southOverlap k hk ξ hgy) hy ?_⟩
    have hBg : B (f (g y)) = (starRingEnd ℂ (g y))^k := liftPower_comp k hk ξ hgy
    change B (f (g y)) = B y
    rw [hBg]
    change (starRingEnd ℂ (starRingEnd ℂ (G (B y))))^k = B y
    rw [show ∀ z : ℂ, starRingEnd ℂ (starRingEnd ℂ z) = z from star_star]
    exact hp
  exact ⟨g, hag, hg, hleft, hright⟩

#print axioms northToSouth_mem_southOverlap
#print axioms isOpen_northOverlap
#print axioms isOpen_southOverlap
#print axioms northToSouth_exists_smooth_localInverse
end CannasHarness.Smooth.Ch24WeightedCircle
