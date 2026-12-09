import CannasHarness.CodexAIGCChapter27LocalHeightSigns
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Set Filter
open scoped Topology

namespace CannasHarness.Chapter27SignedCentralGerms

open Chapter27SignedHeightInterval Chapter27LocalHeightSigns

variable {M K P N : Type*} [TopologicalSpace M]
    [NormedAddCommGroup K] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

private theorem exists_outward_normSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (x : V) :
    ∃ σ : ℝ → V, Continuous σ ∧ σ 0 = x ∧ ∀ t ≥ 0, ‖σ t‖^2 = ‖x‖^2+t := by
  have hv : ∃ v : V, ‖v‖ = 1 ∧ ‖x‖ • v = x := by
    by_cases hx : x = 0
    · obtain ⟨v,hv⟩ := exists_norm_eq V (c := 1) (by norm_num)
      exact ⟨v,hv,by simp [hx]⟩
    · have h : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), inv_mul_cancel₀ h.ne']
      · rw [smul_smul,mul_inv_cancel₀ h.ne',one_smul]
  obtain ⟨v,hv,hx⟩ := hv
  refine ⟨fun t : ℝ ↦ Real.sqrt (‖x‖^2+t) • v, ?_, ?_, ?_⟩
  · exact (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).smul continuous_const
  · change Real.sqrt (‖x‖^2+0) • v = x
    rwa [add_zero,Real.sqrt_sq (norm_nonneg x)]
  · intro t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hv, mul_one,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) ht)]

private theorem localSection_image {V : Type*} [TopologicalSpace V] {q : M} {W : Set M}
    (σ : ℝ → V) (hc : Continuous σ)
    (g : OpenPartialHomeomorph M V) (hW : IsOpen W) (hqW : q ∈ W)
    (hqg : q ∈ g.source) (h0 : σ 0 = g q) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
      σ t ∈ g.target ∧ g.symm (σ t) ∈ W := by
  have hmem : σ 0 ∈ g.target := h0.symm ▸ g.map_source hqg
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ∈ g.target :=
    hc.continuousAt (g.open_target.mem_nhds hmem)
  have hg : ContinuousAt (g.symm : V → M) (σ 0) :=
    g.symm.continuousOn.continuousAt (g.open_target.mem_nhds hmem)
  have hcomp : ContinuousAt (fun t ↦ g.symm (σ t)) 0 := hg.comp hc.continuousAt
  have hq' : g.symm (σ 0) ∈ W := by rwa [h0,g.left_inv hqg]
  have hevent' : ∀ᶠ t in 𝓝 (0 : ℝ), g.symm (σ t) ∈ W := hcomp (hW.mem_nhds hq')
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hevent.and hevent')
  exact ⟨d,hd,fun t ht ↦ hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)⟩

/-- At every point of the zero-height slice in a signed quadratic chart the
intrinsic sides are precisely the positive and negative normal directions.
The point need not be the center of the chart or a critical point. -/
theorem signedChart_central_iff_intrinsic (g : OpenPartialHomeomorph M (K × (P × N)))
    (H : M → ℝ) (c : ℝ)
    (hEq : ∀ x ∈ g.source, H x - c = signedHeight (g x))
    {q : M} (hq : q ∈ g.source) (hq0 : H q = c) :
    (HasLocalRight H q ↔ Nontrivial P) ∧ (HasLocalLeft H q ↔ Nontrivial N) := by
  constructor
  · constructor
    · intro h
      rcases subsingleton_or_nontrivial P with hP | hP
      · obtain ⟨d,hd,hdsub⟩ := h _ g.open_source hq
        have ht : H q+d/2 ∈ Ioo (H q) (H q+d) := ⟨by linarith,by linarith⟩
        obtain ⟨x,hx,he⟩ := hdsub ht
        have hp : (g x).2.1 = 0 := hP.elim _ _
        have heq := hEq x hx
        rw [signedHeight,hp,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at heq
        linarith [sq_nonneg ‖(g x).2.2‖]
      · exact hP
    · intro hP W hw hqw
      letI := hP
      obtain ⟨γ,hγ,hγ0,hγsq⟩ := exists_outward_normSq (g q).2.1
      let σ := fun t : ℝ ↦ ((g q).1, γ t,(g q).2.2)
      have hσ : Continuous σ := continuous_const.prodMk (hγ.prodMk continuous_const)
      have hσ0 : σ 0 = g q := by simp [σ,hγ0]
      obtain ⟨d,hd,hsmall⟩ := localSection_image σ hσ g hw hqw hq hσ0
      refine ⟨d, hd, ?_⟩
      intro y hy
      let t := y-H q
      have ht : 0 < t := sub_pos.mpr hy.1
      have htd : t < d := by dsimp [t]; linarith [hy.2]
      obtain ⟨htg,htW⟩ := hsmall t (by rwa [abs_of_nonneg ht.le])
      refine ⟨g.symm (σ t),htW,?_⟩
      have h := hEq _ (g.map_target htg)
      rw [g.right_inv htg] at h
      change H (g.symm (σ t)) - c = ‖γ t‖^2 - ‖(g q).2.2‖^2 at h
      rw [hγsq t ht.le] at h
      have hzero := hEq q hq
      change H q - c = ‖(g q).2.1‖^2 - ‖(g q).2.2‖^2 at hzero
      dsimp [t] at h
      linarith
  · constructor
    · intro h
      rcases subsingleton_or_nontrivial N with hN | hN
      · obtain ⟨d,hd,hdsub⟩ := h _ g.open_source hq
        have ht : H q-d/2 ∈ Ioo (H q-d) (H q) := ⟨by linarith,by linarith⟩
        obtain ⟨x,hx,he⟩ := hdsub ht
        have hn : (g x).2.2 = 0 := hN.elim _ _
        have heq := hEq x hx
        rw [signedHeight,hn,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at heq
        linarith [sq_nonneg ‖(g x).2.1‖]
      · exact hN
    · intro hN W hw hqw
      letI := hN
      obtain ⟨γ,hγ,hγ0,hγsq⟩ := exists_outward_normSq (g q).2.2
      let σ := fun t : ℝ ↦ ((g q).1,(g q).2.1,γ t)
      have hσ : Continuous σ := continuous_const.prodMk (continuous_const.prodMk hγ)
      have hσ0 : σ 0 = g q := by simp [σ,hγ0]
      obtain ⟨d,hd,hsmall⟩ := localSection_image σ hσ g hw hqw hq hσ0
      refine ⟨d, hd, ?_⟩
      intro y hy
      let t := H q-y
      have ht : 0 < t := sub_pos.mpr hy.2
      have htd : t < d := by dsimp [t]; linarith [hy.1]
      obtain ⟨htg,htW⟩ := hsmall t (by rwa [abs_of_nonneg ht.le])
      refine ⟨g.symm (σ t),htW,?_⟩
      have h := hEq _ (g.map_target htg)
      rw [g.right_inv htg] at h
      change H (g.symm (σ t)) - c = ‖(g q).2.1‖^2 - ‖γ t‖^2 at h
      rw [hγsq t ht.le] at h
      have hzero := hEq q hq
      change H q - c = ‖(g q).2.1‖^2 - ‖(g q).2.2‖^2 at hzero
      dsimp [t] at h
      linarith

/-- An actual nonzero linear height chart has both sides at every point,
regardless of its center. -/
theorem linearChart_intrinsic_both {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : OpenPartialHomeomorph M V) (H : M → ℝ) (c : ℝ)
    (L : V →L[ℝ] ℝ) (v : V) (hv : L v = 1)
    (hEq : ∀ x ∈ g.source, H x - c = L (g x))
    {q : M} (hq : q ∈ g.source) :
    HasLocalRight H q ∧ HasLocalLeft H q := by
  let σ := fun t : ℝ ↦ g q + t • v
  have hσ : Continuous σ := continuous_const.add (continuous_id.smul continuous_const)
  have hσ0 : σ 0 = g q := by simp [σ]
  have hh (W : Set M) (hw : IsOpen W) (hqw : q ∈ W) :
      ∃ d : ℝ, 0 < d ∧ ∀ y, |y-H q| < d → y ∈ H '' W := by
    obtain ⟨d,hd,hsmall⟩ := localSection_image σ hσ g hw hqw hq hσ0
    refine ⟨d,hd,fun y hy ↦ ?_⟩
    obtain ⟨htg,htW⟩ := hsmall (y-H q) hy
    refine ⟨g.symm (σ (y-H q)),htW,?_⟩
    have h := hEq _ (g.map_target htg)
    rw [g.right_inv htg] at h
    change H (g.symm (σ (y-H q))) - c = L (g q + (y-H q) • v) at h
    rw [map_add,map_smul,hv,smul_eq_mul,mul_one] at h
    linarith [hEq q hq]
  constructor
  · intro W hw hqw
    obtain ⟨d,hd,hsmall⟩ := hh W hw hqw
    exact ⟨d,hd,fun y hy ↦ hsmall y (by rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]; linarith [hy.2])⟩
  · intro W hw hqw
    obtain ⟨d,hd,hsmall⟩ := hh W hw hqw
    exact ⟨d,hd,fun y hy ↦ hsmall y (by rw [abs_of_neg (sub_neg.mpr hy.2)]; linarith [hy.1])⟩

end CannasHarness.Chapter27SignedCentralGerms
