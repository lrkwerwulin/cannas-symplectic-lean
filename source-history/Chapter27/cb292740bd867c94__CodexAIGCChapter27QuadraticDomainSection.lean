import CannasHarness.CodexAIGCChapter27QuadraticHeightDomain

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_unit_if_rank (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∃ v : V, (1 < Module.rank ℝ V) → ‖v‖ = 1 := by
  classical
  by_cases h : 1 < Module.rank ℝ V
  · obtain ⟨v,hv⟩ := (isPathConnected_sphere h (0 : V) (zero_le_one : (0 : ℝ) ≤ 1)).nonempty
    exact ⟨v,fun _ ↦ by simpa only [Metric.mem_sphere,dist_zero_right] using hv⟩
  · exact ⟨0,fun hu ↦ (h hu).elim⟩

theorem exists_continuous_modelHeightDomain_section {rp rm : ℝ} (hrp : 0 < rp) (hrm : 0 < rm) :
    ∃ g : ℝ → E × F, Continuous g ∧ g 0 = 0 ∧
      ∀ t ∈ modelHeightDomain (E := E) (F := F) rp rm, g t ∈ boxSlice rp rm t := by
  obtain ⟨p,hp⟩ := exists_unit_if_rank E
  obtain ⟨m,hm⟩ := exists_unit_if_rank F
  refine ⟨signedSection p m,continuous_signedSection p m,by simp [signedSection],?_⟩
  intro t ht
  change t = 0 ∨ (1 < Module.rank ℝ E ∧ 0 < t ∧ t < rp^2) ∨
    (1 < Module.rank ℝ F ∧ -(rm^2) < t ∧ t < 0) at ht
  have hx : 0 ≤ max t 0 := le_max_right _ _
  have hy : 0 ≤ max (-t) 0 := le_max_right _ _
  have hr : t ∈ Ioo (-(rm^2)) (rp^2) := by
    refine ⟨?_,?_⟩ <;> rcases ht with rfl | ⟨_,ht,hp'⟩ | ⟨_,hm',ht⟩
    · linarith only [pow_pos hrm (2 : ℕ)]
    · linarith only [pow_pos hrm (2 : ℕ),ht]
    · exact hm'
    · exact pow_pos hrp _
    · exact hp'
    · exact ht.trans (pow_pos hrp _)
  have hN₁ : ‖(signedSection p m t).1‖ = Real.sqrt (max t 0) := by
    change ‖Real.sqrt (max t 0) • p‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases ht with rfl | ⟨h,_,_⟩ | ⟨_,_,hn⟩
    · simp
    · rw [hp h,mul_one]
    · rw [max_eq_right hn.le,Real.sqrt_zero,zero_mul]
  have hN₂ : ‖(signedSection p m t).2‖ = Real.sqrt (max (-t) 0) := by
    change ‖Real.sqrt (max (-t) 0) • m‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases ht with rfl | ⟨_,hn,_⟩ | ⟨h,_,_⟩
    · simp
    · rw [max_eq_right (neg_nonpos.mpr hn.le),Real.sqrt_zero,zero_mul]
    · rw [hm h,mul_one]
  refine ⟨?_,?_,?_⟩
  · rw [hN₁]
    exact (Real.sqrt_lt hx hrp.le).2 (max_lt_iff.mpr ⟨hr.2,pow_pos hrp _⟩)
  · rw [hN₂]
    exact (Real.sqrt_lt hy hrm.le).2 (max_lt_iff.mpr ⟨by linarith only [hr.1],pow_pos hrm _⟩)
  · change ‖(signedSection p m t).1‖^2 - ‖(signedSection p m t).2‖^2 = t
    rw [hN₁,hN₂,Real.sq_sqrt hx,Real.sq_sqrt hy]
    by_cases hz : 0 ≤ t
    · rw [max_eq_left hz,max_eq_right (neg_nonpos.mpr hz),sub_zero]
    · have hneg : t ≤ 0 := le_of_not_ge hz
      rw [max_eq_right hneg,max_eq_left (neg_nonneg.mpr hneg),zero_sub,neg_neg]

end CannasHarness.Smooth.Ch27QuadraticSlice
