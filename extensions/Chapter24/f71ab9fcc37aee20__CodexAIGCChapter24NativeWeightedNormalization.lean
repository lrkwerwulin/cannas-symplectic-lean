import CannasHarness.CodexAIGCChapter24NativeWeightedRadial

/-! Continuous normalization of a nonzero weighted homogeneous
vector to the literal negative moment level. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

open Set Filter
open scoped Topology

namespace CannasHarness.Smooth.Ch24WeightedProjective

variable {ι : Type*} [Fintype ι] (k : ι → ℕ) (hk : ∀ i, 0 < k i)

/-- The true space of nonzero homogeneous coordinates. -/
abbrev WeightedRaw (ι : Type*) := {z : ι → ℂ // z ≠ 0}

/-- The literal level of the source's negative quadratic function. -/
abbrev WeightedMomentLevel (ξ : ℝ) := {z : ι → ℂ // weightedMoment k z = ξ}

theorem weightedMoment_energy_iff (z : ι → ℂ) (ξ : ℝ) :
    weightedMoment k z = ξ ↔ weightedEnergy k z = -(2:ℝ) * ξ := by
  unfold weightedMoment
  constructor
  · intro h
    have h' := (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp h
    calc
      weightedEnergy k z = -(ξ * 2) := (by simpa only [neg_neg] using congrArg Neg.neg h')
      _ = -(2:ℝ) * ξ := by ring
  · intro h
    apply (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
    rw [h]
    ring

theorem weightedMomentLevel_ne_zero {ξ : ℝ} (hξ : ξ < 0) (p : WeightedMomentLevel k ξ) :
    p.val ≠ 0 := by
  intro h
  have hc := (weightedMoment_energy_iff k p.val ξ).mp p.property
  rw [h,weightedEnergy_zerovec] at hc
  have hp : 0 < -(2:ℝ) * ξ :=
    mul_pos_of_neg_of_neg (by norm_num) hξ
  exact hp.ne' hc.symm

/-- The positive real radius of a nonzero vector at energy c. -/
def weightedRadius {c : ℝ} (hc : 0 < c) (z : WeightedRaw ι) : ℝ :=
  Classical.choose (existsUnique_weightedRadius k hk z.property hc).exists

theorem weightedRadius_spec {c : ℝ} (hc : 0 < c) (z : WeightedRaw ι) :
    0 < weightedRadius k hk hc z ∧
      weightedEnergy k (weightedScale k (weightedRadius k hk hc z : ℂ) z.val) = c :=
  Classical.choose_spec (existsUnique_weightedRadius k hk z.property hc).exists

theorem weightedRadius_eq {c : ℝ} (hc : 0 < c) (z : WeightedRaw ι) {t : ℝ}
    (ht : 0 < t) (he : weightedEnergy k (weightedScale k (t : ℂ) z.val) = c) :
    t = weightedRadius k hk hc z := by
  obtain ⟨hr,hc'⟩ := weightedRadius_spec k hk hc z
  exact (weightedEnergy_strictMonoOn k hk z.property).injOn ht.le hr.le (he.trans hc'.symm)

/-- The radius depends continuously on the whole nonzero vector,
even if the set of its nonzero coordinates changes. The proof traps
the unique root between nearby test radii. -/
theorem weightedRadius_continuous {c : ℝ} (hc : 0 < c) :
    Continuous (weightedRadius k hk hc) := by
  let R := weightedRadius k hk hc
  let F := fun (t : ℝ) (z : WeightedRaw ι) ↦
    weightedEnergy k (weightedScale k (t : ℂ) z.val)
  have hF (t : ℝ) : Continuous (F t) := (weightedEnergy_continuous k).comp
    ((weightedScale_continuous k).comp (continuous_const.prodMk continuous_subtype_val))
  have hR (z : WeightedRaw ι) : 0 < R z ∧ F (R z) z = c := weightedRadius_spec k hk hc z
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    by_cases h : 0 ≤ a
    · have hval : F a z < c := by
        rw [← (hR z).2]
        exact (weightedEnergy_strictMonoOn k hk z.property) h (hR z).1.le ha
      have hnear : ∀ᶠ w : WeightedRaw ι in 𝓝 z, F a w < c :=
        (hF a).continuousAt.eventually_lt continuousAt_const hval
      filter_upwards [hnear] with w hw
      by_contra! hn
      have hm := (weightedEnergy_strictMonoOn k hk w.property).monotoneOn (hR w).1.le h hn
      change F (R w) w ≤ F a w at hm
      rw [(hR w).2] at hm
      exact (not_le_of_gt hw) hm
    · exact Eventually.of_forall fun w ↦ (lt_of_not_ge h).trans (hR w).1
  · intro b hb
    have hb0 : 0 ≤ b := ((hR z).1.trans hb).le
    have hval : c < F b z := by
      rw [← (hR z).2]
      exact (weightedEnergy_strictMonoOn k hk z.property) (hR z).1.le hb0 hb
    have hnear : ∀ᶠ w : WeightedRaw ι in 𝓝 z, c < F b w :=
      continuousAt_const.eventually_lt (hF b).continuousAt hval
    filter_upwards [hnear] with w hw
    by_contra! hn
    have hm := (weightedEnergy_strictMonoOn k hk w.property).monotoneOn hb0 (hR w).1.le hn
    change F b w ≤ F (R w) w at hm
    rw [(hR w).2] at hm
    exact (not_le_of_gt hw) hm

/-- Actual inclusion of the negative moment level into the nonzero
weighted homogeneous space. -/
def weightedLevelInclusion {ξ : ℝ} (hξ : ξ < 0) (p : WeightedMomentLevel k ξ) : WeightedRaw ι :=
  ⟨p.val,weightedMomentLevel_ne_zero k hξ p⟩

theorem weightedLevelInclusion_continuous {ξ : ℝ} (hξ : ξ < 0) :
    Continuous (weightedLevelInclusion k hξ) := continuous_subtype_val.subtype_mk _

theorem weightedMoment_targetPos {ξ : ℝ} (hξ : ξ < 0) :
    0 < -(2:ℝ) * ξ := mul_pos_of_neg_of_neg (by norm_num) hξ

/-- Continuous weighted scalar normalization at the actual value ξ. -/
def weightedNormalize {ξ : ℝ} (hξ : ξ < 0) (z : WeightedRaw ι) : WeightedMomentLevel k ξ :=
  let c := weightedMoment_targetPos hξ
  ⟨weightedScale k (weightedRadius k hk c z : ℂ) z.val,
    (weightedMoment_energy_iff k _ ξ).mpr (weightedRadius_spec k hk c z).2⟩

theorem weightedNormalize_continuous {ξ : ℝ} (hξ : ξ < 0) :
    Continuous (weightedNormalize k hk hξ) := by
  apply Continuous.subtype_mk
  exact (weightedScale_continuous k).comp
    ((Complex.continuous_ofReal.comp
      (weightedRadius_continuous k hk (weightedMoment_targetPos hξ))).prodMk continuous_subtype_val)

theorem weightedNormalize_level {ξ : ℝ} (hξ : ξ < 0) (p : WeightedMomentLevel k ξ) :
    weightedNormalize k hk hξ (weightedLevelInclusion k hξ p) = p := by
  have h := weightedRadius_eq k hk (weightedMoment_targetPos hξ) (weightedLevelInclusion k hξ p)
    (t := 1) zero_lt_one (by
      change weightedEnergy k (weightedScale k ((1:ℝ):ℂ) p.val) = -(2:ℝ) * ξ
      simpa only [Complex.ofReal_one,weightedScale_one] using
        (weightedMoment_energy_iff k p.val ξ).mp p.property)
  apply Subtype.ext
  change weightedScale k (weightedRadius k hk (weightedMoment_targetPos hξ)
    (weightedLevelInclusion k hξ p) : ℂ) p.val = p.val
  rw [← h,Complex.ofReal_one,weightedScale_one]

end CannasHarness.Smooth.Ch24WeightedProjective
