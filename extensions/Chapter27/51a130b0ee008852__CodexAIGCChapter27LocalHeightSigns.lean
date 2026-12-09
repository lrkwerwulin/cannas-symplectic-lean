import CannasHarness.CodexAIGCChapter27SignedHeightInterval

open Set Filter
open scoped Topology

namespace CannasHarness.Chapter27LocalHeightSigns

open Chapter27SignedHeightInterval

variable {M : Type*} [TopologicalSpace M]

/-- An intrinsic local side, not depending on the construction of a chart. -/
def HasLocalRight (H : M → ℝ) (p : M) : Prop :=
  ∀ W : Set M, IsOpen W → p ∈ W → ∃ d : ℝ, 0 < d ∧ Ioo (H p) (H p + d) ⊆ H '' W

def HasLocalLeft (H : M → ℝ) (p : M) : Prop :=
  ∀ W : Set M, IsOpen W → p ∈ W → ∃ d : ℝ, 0 < d ∧ Ioo (H p - d) (H p) ⊆ H '' W

private theorem section_inside_realBall (H : M → ℝ) {p : M} {U W : Set M}
    (hpU : p ∈ U) (hWo : IsOpen W) (hpW : p ∈ W)
    (σ : ℝ → M) (hc : ContinuousOn σ (H '' U)) (hp : σ (H p) = p) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ H '' U, |t - H p| < e → σ t ∈ W := by
  have T : Tendsto σ (𝓝[H '' U] (H p)) (𝓝 (σ (H p))) :=
    hc (H p) (mem_image_of_mem H hpU)
  have hw : σ ⁻¹' W ∈ 𝓝[H '' U] (H p) :=
    T (hWo.mem_nhds (hp.symm ▸ hpW))
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hw
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨e, he, fun t ht ht' ↦ hsub ⟨hball ?_, ht⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq] using ht'

/-- Any signed local box with a continuous section through the base point
recovers the same intrinsic rise/fall flags, in both directions. -/
theorem signedBox_iff_intrinsic (H : M → ℝ) {p : M} {U : Set M} {r : ℝ} {pos neg : Prop}
    (hr : 0 < r) (hu : IsOpen U) (hpu : p ∈ U)
    (hi : H '' U = (fun t : ℝ ↦ H p + t) '' signedHeightInterval pos neg r)
    (σ : ℝ → M) (hs : ContinuousOn σ (H '' U)) (hp : σ (H p) = p)
    (hval : ∀ t ∈ H '' U, H (σ t) = t) :
    (HasLocalRight H p ↔ pos) ∧ (HasLocalLeft H p ↔ neg) := by
  classical
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  constructor
  · constructor
    · intro h
      by_contra hnp
      obtain ⟨d, hd, hsub⟩ := h U hu hpu
      have hh : H p + d/2 ∈ H '' U := hsub ⟨by linarith, by linarith⟩
      rw [hi] at hh
      obtain ⟨x, hx, eq⟩ := hh
      have hx' : x ≤ 0 := by
        simpa only [signedHeightInterval, mem_setOf_eq, if_neg hnp] using hx.2
      linarith
    · intro hpos W hWo hpW
      obtain ⟨e, he, hshr⟩ := section_inside_realBall H hpu hWo hpW σ hs hp
      refine ⟨min e (r^2), lt_min he hr2, ?_⟩
      intro t ht
      have txp : 0 < t-H p := sub_pos.mpr ht.1
      have txlt : t-H p < r^2 := by linarith [min_le_right e (r^2), ht.2]
      have te : |t-H p| < e := by
        rw [abs_of_nonneg txp.le]
        linarith [min_le_left e (r^2), ht.2]
      have htU : t ∈ H '' U := by
        rw [hi]
        refine ⟨t-H p, ?_, by ring⟩
        change (if neg then -(r^2) < t-H p else 0 ≤ t-H p) ∧
          (if pos then t-H p < r^2 else t-H p ≤ 0)
        exact ⟨by split <;> linarith, by simp only [if_pos hpos]; exact txlt⟩
      exact ⟨σ t, hshr t htU te, hval t htU⟩
  · constructor
    · intro h
      by_contra hnn
      obtain ⟨d, hd, hsub⟩ := h U hu hpu
      have hh : H p - d/2 ∈ H '' U := hsub ⟨by linarith, by linarith⟩
      rw [hi] at hh
      obtain ⟨x, hx, eq⟩ := hh
      have hx' : 0 ≤ x := by
        simpa only [signedHeightInterval, mem_setOf_eq, if_neg hnn] using hx.1
      linarith
    · intro hneg W hWo hpW
      obtain ⟨e, he, hshr⟩ := section_inside_realBall H hpu hWo hpW σ hs hp
      refine ⟨min e (r^2), lt_min he hr2, ?_⟩
      intro t ht
      have txn : t-H p < 0 := sub_neg.mpr ht.2
      have txlt : -(r^2) < t-H p := by linarith [min_le_right e (r^2),ht.1]
      have te : |t-H p| < e := by
        rw [abs_of_neg txn]
        linarith [min_le_left e (r^2),ht.1]
      have htU : t ∈ H '' U := by
        rw [hi]
        refine ⟨t-H p, ?_, by ring⟩
        change (if neg then -(r^2) < t-H p else 0 ≤ t-H p) ∧
          (if pos then t-H p < r^2 else t-H p ≤ 0)
        exact ⟨by simp only [if_pos hneg]; exact txlt, by split <;> linarith⟩
      exact ⟨σ t, hshr t htU te, hval t htU⟩

end CannasHarness.Chapter27LocalHeightSigns
