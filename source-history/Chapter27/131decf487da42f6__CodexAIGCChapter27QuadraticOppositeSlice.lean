import CannasHarness.CodexAIGCChapter27QuadraticPositiveSlicePaths

/-! Swap the sign of actual slice paths and construct a height section through zero. -/
set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem negativeSlice_pathConnected_of_sphere {rp rm t : ℝ} (ht : t < 0)
    (hp : 0 < rp) (hm : Real.sqrt (-t) < rm)
    (hs : IsPathConnected (Metric.sphere (0 : F) (Real.sqrt (-t)))) :
    IsPathConnected (boxSlice (E := E) (F := F) rp rm t) := by
  have h := (positiveSlice_pathConnected_of_sphere (E := F) (F := E)
    (neg_pos.mpr ht) hm hp hs).image continuous_swap
  have he : (Prod.swap : F × E → E × F) '' boxSlice rm rp (-t) = boxSlice rp rm t := by
    ext p
    constructor
    · rintro ⟨q,⟨hq₁,hq₂,hqh⟩,rfl⟩
      have hq : ‖q.1‖^2-‖q.2‖^2 = -t := hqh
      exact ⟨hq₂,hq₁,by change ‖q.2‖^2-‖q.1‖^2 = t; linarith only [hq]⟩
    · rintro ⟨hp₁,hp₂,hph⟩
      have hq : ‖p.1‖^2-‖p.2‖^2 = t := hph
      exact ⟨p.swap,⟨hp₂,hp₁,by change ‖p.2‖^2-‖p.1‖^2 = -t; linarith only [hq]⟩,by simp⟩
  rwa [he] at h

noncomputable def signedSection (p : E) (m : F) (t : ℝ) : E × F :=
  (Real.sqrt (max t 0) • p, Real.sqrt (max (-t) 0) • m)

theorem continuous_signedSection (p : E) (m : F) : Continuous (signedSection p m) := by
  exact ((Real.continuous_sqrt.comp (continuous_id.max continuous_const)).smul continuous_const).prodMk
    ((Real.continuous_sqrt.comp (continuous_id.neg.max continuous_const)).smul continuous_const)

theorem signedSection_mem {p : E} {m : F} (hp : ‖p‖ = 1) (hm : ‖m‖ = 1)
    {rp rm : ℝ} (hrp : 0 < rp) (hrm : 0 < rm)
    {t : ℝ} (ht : t ∈ Ioo (-(rm^2)) (rp^2)) :
    signedSection p m t ∈ boxSlice rp rm t := by
  have hx : 0 ≤ max t 0 := le_max_right _ _
  have hy : 0 ≤ max (-t) 0 := le_max_right _ _
  have hN₁ : ‖(signedSection p m t).1‖ = Real.sqrt (max t 0) := by
    change ‖Real.sqrt (max t 0) • p‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),hp,mul_one]
  have hN₂ : ‖(signedSection p m t).2‖ = Real.sqrt (max (-t) 0) := by
    change ‖Real.sqrt (max (-t) 0) • m‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),hm,mul_one]
  refine ⟨?_,?_,?_⟩
  · rw [hN₁]
    exact (Real.sqrt_lt hx hrp.le).2 (max_lt_iff.mpr ⟨ht.2,pow_pos hrp _⟩)
  · rw [hN₂]
    exact (Real.sqrt_lt hy hrm.le).2 (max_lt_iff.mpr ⟨by linarith [ht.1],pow_pos hrm _⟩)
  · change ‖(signedSection p m t).1‖^2 - ‖(signedSection p m t).2‖^2 = t
    rw [hN₁,hN₂,Real.sq_sqrt hx,Real.sq_sqrt hy]
    by_cases hz : 0 ≤ t
    · rw [max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),sub_zero]
    · have hneg : t ≤ 0 := le_of_not_ge hz
      rw [max_eq_right hneg,max_eq_left (neg_nonneg.mpr hneg),zero_sub,neg_neg]

end CannasHarness.Smooth.Ch27QuadraticSlice
