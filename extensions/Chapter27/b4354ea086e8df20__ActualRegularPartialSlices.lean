import CannasHarness.JointRegularCoordinate
import CannasHarness.RelativeLevelHomeomorph
import CannasHarness.CodexAIGCChapter27LinearHeightSection
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch27ActualRegularPartialSlices

open Ch27JointRegularCoordinate
open CannasHarness.Topology.Ch27RelativeLevel
open CannasHarness.Chapter27LinearHeightSection

variable {E W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Use the original maps and regularity in their actual manifold
coordinates. The source is open in the true partial-level subtype. -/
theorem actual_partialLevel_linearHeight
    (f : M → W) (H : M → ℝ) (p : M)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ f)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H)
    (L : E →L[ℝ] W) (l : E →L[ℝ] ℝ)
    (df : HasFDerivAt (f ∘ (chartAt E p).symm) L (chartAt E p p))
    (dh : HasFDerivAt (H ∘ (chartAt E p).symm) l (chartAt E p p))
    (hL : Surjective L) (hl : ∃ v ∈ L.ker, l v ≠ 0) :
    let S : Set M := {q | f q = f p}
    let pS : S := ⟨p, rfl⟩
    ∃ (c : OpenPartialHomeomorph S L.ker) (v : L.ker),
      pS ∈ c.source ∧ c pS = 0 ∧ l v = 1 ∧
      ∀ q ∈ c.source, H q - H p = l (c q) := by
  letI := FiniteDimensional.complete ℝ E
  let S : Set M := {q | f q = f p}
  let pS : S := ⟨p, rfl⟩
  let κ := chartAt E p
  have hp : p ∈ κ.source := mem_chart_source E p
  let F : E → W × ℝ := fun y ↦ (f (κ.symm y), H (κ.symm y))
  have hfc : ContDiffOn ℝ ∞ (f ∘ κ.symm) κ.target :=
    (hf.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hhc : ContDiffOn ℝ ∞ (H ∘ κ.symm) κ.target :=
    (hH.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  have hF : ContDiffOn ℝ ∞ F κ.target := hfc.prodMk hhc
  obtain ⟨e,R,he,_hes,he0,hR,heq⟩ :=
    joint_open_linear_coordinate F κ.target κ.open_target (κ p) (κ.map_source hp)
      hF (L.prod l) (df.prodMk dh) (joint_surjective L l hL hl)
  let d := κ.trans e
  let j := Homeomorph.refl (L.ker : Set E)
  have hd (q : M) (hq : q ∈ d.source) :
      (L (d q), l (d q)) = (f q - f p, H q - H p) := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    have h := heq (κ q) hq.2
    change (L (d q), l (d q)) = (f (κ.symm (κ q)) - f (κ.symm (κ p)),
      H (κ.symm (κ q)) - H (κ.symm (κ p))) at h
    rwa [κ.left_inv hq.1, κ.left_inv hp] at h
  have hS (q : M) (hq : q ∈ d.source) : q ∈ S ↔ d q ∈ L.ker := by
    change f q = f p ↔ L (d q) = 0
    have he : L (d q) = f q - f p := congrArg Prod.fst (hd q hq)
    rw [he]
    exact sub_eq_zero.symm
  obtain ⟨c,hc,_ht,hfwd,_hinv⟩ := relativeChart d S (L.ker : Set E) j pS 0 hS
  have hp' : pS ∈ c.source := by
    rw [hc, OpenPartialHomeomorph.trans_source]
    exact ⟨hp,he⟩
  have hc0 : c pS = 0 := Subtype.ext ((hfwd _ hp').trans he0)
  have hR1 := congrArg (fun A : (W × ℝ) →L[ℝ] (W × ℝ) ↦ A (0,1)) hR
  change (L (R (0,1)), l (R (0,1))) = (0,1) at hR1
  refine ⟨c, ⟨R (0,1), congrArg Prod.fst hR1⟩, hp', hc0, congrArg Prod.snd hR1, ?_⟩
  intro q hq
  have hq' : (q : M) ∈ d.source := by rwa [hc] at hq
  have hval : (c q).val = d q := hfwd q hq
  rw [hval]
  exact (congrArg Prod.snd (hd q hq')).symm

/-- A section through any chart point, surviving in any given open
overlap containing that point. No global section or gluing is assumed. -/
theorem linearHeight_section_through_point {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : OpenPartialHomeomorph X V) (p q : X) (H : X → ℝ)
    (L : V →L[ℝ] ℝ) (v : V) (hv : L v = 1)
    (hH : ∀ x ∈ c.source, H x - H p = L (c x))
    (hq : q ∈ c.source) (U : Set X) (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ (d : ℝ) (σ : ℝ → X), 0 < d ∧
      ContinuousOn σ (Ioo (H q - d) (H q + d)) ∧ σ (H q) = q ∧
      ∀ t ∈ Ioo (H q - d) (H q + d), σ t ∈ c.source ∩ U ∧ H (σ t) = t := by
  let γ : ℝ → V := fun t ↦ c q + (t-H q) • v
  have hγ : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hγq : γ (H q) = c q := by simp [γ]
  have hG := (c.symm.isOpen_inter_preimage hU).preimage hγ
  have hGq : H q ∈ γ ⁻¹' (c.target ∩ c.symm ⁻¹' U) := by
    change γ (H q) ∈ c.target ∩ c.symm ⁻¹' U
    rw [hγq]
    exact ⟨c.map_source hq, by simpa only [mem_preimage, c.left_inv hq] using hqU⟩
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hG (H q) hGq
  have hi (t : ℝ) (ht : t ∈ Ioo (H q-d) (H q+d)) :
      γ t ∈ c.target ∩ c.symm ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨d,c.symm ∘ γ,hd,c.symm.continuousOn.comp hγ.continuousOn
    (fun t ht ↦ (hi t ht).1),?_,?_⟩
  · exact (congrArg c.symm hγq).trans (c.left_inv hq)
  · intro t ht
    obtain ⟨hyt,hyu⟩ := hi t ht
    refine ⟨⟨c.map_target hyt,hyu⟩,?_⟩
    have he := hH (c.symm (γ t)) (c.map_target hyt)
    rw [c.right_inv hyt] at he
    change H (c.symm (γ t)) - H p = L (c q + (t-H q) • v) at he
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, ← hH q hq] at he
    change H (c.symm (γ t)) = t
    linarith

theorem actual_partialLevel_open_section_and_slices
    (f : M → W) (H : M → ℝ) (p : M)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ f)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H)
    (L : E →L[ℝ] W) (l : E →L[ℝ] ℝ)
    (df : HasFDerivAt (f ∘ (chartAt E p).symm) L (chartAt E p p))
    (dh : HasFDerivAt (H ∘ (chartAt E p).symm) l (chartAt E p p))
    (hL : Surjective L) (hl : ∃ v ∈ L.ker, l v ≠ 0) :
    let S : Set M := {q | f q = f p}
    let pS : S := ⟨p, rfl⟩
    let h : S → ℝ := fun q ↦ H q
    ∀ U : Set S, IsOpen U → pS ∈ U →
      ∃ (V : Set S) (d : ℝ), 0 < d ∧ IsOpen V ∧ pS ∈ V ∧ V ⊆ U ∧
        IsPathConnected V ∧ h '' V = Ioo (H p - d) (H p + d) ∧
        (∃ σ : ℝ → S, ContinuousOn σ (h '' V) ∧ σ (H p) = pS ∧
          ∀ t ∈ h '' V, σ t ∈ V ∧ h (σ t) = t) ∧
        (∀ b : ℝ, {q ∈ V | h q = b}.Nonempty → IsPathConnected {q ∈ V | h q = b}) ∧
        ∀ q ∈ V, ∀ O : Set S, IsOpen O → q ∈ O →
          ∃ (r : ℝ) (γ : ℝ → S), 0 < r ∧
            ContinuousOn γ (Ioo (h q - r) (h q + r)) ∧ γ (h q) = q ∧
            ∀ t ∈ Ioo (h q - r) (h q + r), γ t ∈ O ∧ h (γ t) = t := by
  dsimp only
  intro U hU hpU
  obtain ⟨c,v,hpc,hc0,hv,hc⟩ := actual_partialLevel_linearHeight f H p hf hH L l df dh hL hl
  let h : {q | f q = f p} → ℝ := fun q ↦ H q
  let Lh := l.comp L.ker.subtypeL
  obtain ⟨V,d,hd,hV,hpV,hVU,hPV,hI,hsec,hslice⟩ :=
    linearHeightChart_exists_open_section_and_slices c ⟨p,rfl⟩ hpc hc0 h Lh v hv hc
      (U ∩ c.source) (hU.inter c.open_source) ⟨hpU,hpc⟩
  refine ⟨V,d,hd,hV,hpV,hVU.trans inter_subset_left,hPV,hI,hsec,hslice,?_⟩
  intro q hqV O hO hq
  obtain ⟨r,γ,hr,hγ,he,hγO⟩ :=
    linearHeight_section_through_point c ⟨p,rfl⟩ q h Lh v hv hc (hVU hqV).2 O hO hq
  exact ⟨r,γ,hr,hγ,he,fun t ht ↦ ⟨(hγO t ht).1.2,(hγO t ht).2⟩⟩

end CannasHarness.Smooth.Ch27ActualRegularPartialSlices
