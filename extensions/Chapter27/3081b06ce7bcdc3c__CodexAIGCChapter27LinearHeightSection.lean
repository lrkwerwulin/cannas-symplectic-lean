import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Composition

open Set Metric

namespace CannasHarness.Chapter27LinearHeightSection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]

/-- On the same arbitrarily small open patch of a chart straightened to a
nonzero linear functional, the image is a two-sided interval and the center
extends to a continuous section; every nonempty level is path connected. -/
theorem linearHeightChart_exists_open_section_and_slices
    (e : OpenPartialHomeomorph M E) (p : M) (hp : p ∈ e.source) (h0 : e p = 0)
    (H : M → ℝ) (L : E →L[ℝ] ℝ) (v : E) (hv : L v = 1)
    (he : ∀ x ∈ e.source, H x - H p = L (e x))
    (W : Set M) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ (U : Set M) (d : ℝ), 0 < d ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      IsPathConnected U ∧ H '' U = Ioo (H p - d) (H p + d) ∧
      (∃ σ : ℝ → M, ContinuousOn σ (H '' U) ∧ σ (H p) = p ∧
        ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
      ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  have hp' : (0 : E) ∈ e.target ∩ e.symm ⁻¹' W := by
    rw [← h0]
    exact ⟨e.map_source hp, by simpa only [mem_preimage, e.left_inv hp] using hpW⟩
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp (e.symm.isOpen_inter_preimage hW) 0 hp'
  let d := r / (‖v‖ + 1)
  have hden : 0 < ‖v‖+1 := by positivity
  have hd : 0 < d := div_pos hr hden
  have hrd : d * ‖v‖ < r := by
    calc
      d * ‖v‖ < d * (‖v‖+1) := mul_lt_mul_of_pos_left (by linarith) hd
      _ = r := div_mul_cancel₀ _ hden.ne'
  let V : Set E := ball 0 r ∩ (L : E → ℝ) ⁻¹' Ioo (-d) d
  have hVopen : IsOpen V := isOpen_ball.inter (isOpen_Ioo.preimage L.continuous)
  have hVconv : Convex ℝ V := (convex_ball _ _).inter ((convex_Ioo (-d) d).linear_preimage L.toLinearMap)
  have hV0 : (0 : E) ∈ V := ⟨mem_ball_self hr, by
    change L 0 ∈ Ioo (-d) d
    rw [map_zero]
    exact ⟨neg_neg_of_pos hd, hd⟩⟩
  have hVT : V ⊆ e.target := fun _ hy ↦ (hrW hy.1).1
  let U : Set M := e.source ∩ e ⁻¹' V
  have hUe : U = (e.symm : E → M) '' V := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx.2, e.left_inv hx.1⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨e.map_target (hVT hy), ?_⟩
      change e (e.symm y) ∈ V
      rwa [e.right_inv (hVT hy)]
  have hray (t : ℝ) (ht : t ∈ Ioo (-d) d) : t • v ∈ V ∧ L (t • v) = t := by
    have hL : L (t • v) = t := by simp [map_smul, hv]
    refine ⟨⟨?_, ?_⟩, hL⟩
    · change dist (t • v) 0 < r
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ((abs_lt.mpr ht).le) (norm_nonneg v)).trans_lt hrd
    · change L (t • v) ∈ Ioo (-d) d
      rwa [hL]
  have hI : H '' U = Ioo (H p - d) (H p + d) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hL := hx.2.2
      change L (e x) ∈ Ioo (-d) d at hL
      rw [← he x hx.1] at hL
      exact ⟨by linarith [hL.1], by linarith [hL.2]⟩
    · intro ht
      have ht' : t - H p ∈ Ioo (-d) d := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨hy,hLy⟩ := hray (t - H p) ht'
      have hS : e.symm ((t - H p) • v) ∈ U := hUe.symm ▸ ⟨_,hy,rfl⟩
      have h := he _ hS.1
      rw [e.right_inv (hVT hy), hLy] at h
      exact ⟨_,hS,by linarith⟩
  refine ⟨U,d,hd,e.isOpen_inter_preimage hVopen,⟨hp,by change e p ∈ V; rwa [h0]⟩,
    ?_,?_,hI,?_,?_⟩
  · intro x hx
    have hh := (hrW hx.2.1).2
    change e.symm (e x) ∈ W at hh
    simpa only [e.left_inv hx.1] using hh
  · rw [hUe]
    exact (hVconv.isPathConnected ⟨0,hV0⟩).image' (e.symm.continuousOn.mono hVT)
  · let σ : ℝ → M := fun t ↦ e.symm ((t - H p) • v)
    have hrayH (t : ℝ) (ht : t ∈ H '' U) :
        (t - H p) • v ∈ V ∧ L ((t - H p) • v) = t - H p := by
      rw [hI] at ht
      exact hray (t - H p) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact e.symm.continuousOn.comp
        ((continuous_id.sub continuous_const).smul continuous_const).continuousOn
        (fun t ht ↦ hVT (hrayH t ht).1)
    · change e.symm ((H p - H p) • v) = p
      rw [sub_self, zero_smul, ← h0, e.left_inv hp]
    · intro t ht
      obtain ⟨hy,hLy⟩ := hrayH t ht
      have hS : σ t ∈ U := hUe.symm ▸ ⟨_,hy,rfl⟩
      refine ⟨hS,?_⟩
      have h := he _ hS.1
      change H (σ t) - H p = L (e (e.symm ((t - H p) • v))) at h
      rw [e.right_inv (hVT hy), hLy] at h
      linarith
  · intro t hne
    let K := V ∩ (L : E → ℝ) ⁻¹' {t - H p}
    have hKT : K ⊆ e.target := inter_subset_left.trans hVT
    have hKC : Convex ℝ K := hVconv.inter ((convex_singleton _).linear_preimage L.toLinearMap)
    have heq : {x ∈ U | H x = t} = (e.symm : E → M) '' K := by
      ext x
      constructor
      · intro hx
        have h : L (e x) = t - H p := (he x hx.1.1).symm.trans (by rw [hx.2])
        exact ⟨e x,⟨hx.1.2,h⟩,e.left_inv hx.1.1⟩
      · rintro ⟨y,hy,rfl⟩
        have hS : e.symm y ∈ U := hUe.symm ▸ ⟨y,hy.1,rfl⟩
        have h := he _ hS.1
        rw [e.right_inv (hKT hy)] at h
        have hL : L y = t - H p := hy.2
        exact ⟨hS, by linarith⟩
    rw [heq] at hne ⊢
    obtain ⟨_,y,hy,_⟩ := hne
    exact (hKC.isPathConnected ⟨y,hy⟩).image' (e.symm.continuousOn.mono hKT)

end CannasHarness.Chapter27LinearHeightSection
