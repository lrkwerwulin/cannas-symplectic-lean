import CannasHarness.Ch22KKSChartSectionLocalization

/-! Cannas HW17(4),(5), p.139/PDF147:b003. Shrink an actual written
section from the verified native localization so both actual chart
source inequalities used in later chain rules are explicit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch22KKSChartSectionDomains
open Ch22KKSChartSectionLocalization

variable {D E G M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem native_section_localization_with_domains
    (p : G → M) (s : M → G) {W : Set M} (hW : IsOpen W)
    (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ p)
    (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ s W) (hps : EqOn (p ∘ s) id W)
    (a : G) (b : M) (y : E) (hy : y ∈ (chartAt E b).target)
    (hyw : (chartAt E b).symm y ∈ W) (hys : s ((chartAt E b).symm y) ∈ (chartAt D a).source) :
    let e := chartAt E b
    let c := chartAt D a
    let f : D → E := e ∘ p ∘ c.symm
    let g : E → D := c ∘ s ∘ e.symm
    ∃ (U : Set D) (V : Set E),
      IsOpen U ∧ IsOpen V ∧ y ∈ V ∧ U ⊆ c.target ∧ V ⊆ e.target ∧
      MapsTo (p ∘ c.symm) U e.source ∧ MapsTo e.symm V W ∧ MapsTo (s ∘ e.symm) V c.source ∧
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g V ∧
      MapsTo f U V ∧ MapsTo g V U ∧ EqOn (f ∘ g) id V := by
  let e := chartAt E b
  let c := chartAt D a
  let f : D → E := e ∘ p ∘ c.symm
  let g : E → D := c ∘ s ∘ e.symm
  obtain ⟨U,V,hU,hV,hyV,hUc,hVe,hf,hg,hfV,hgU,hfg⟩ :=
    native_smooth_section_written_open p s hW hp hs hps a b y hy hyw hys
  let V' : Set E := {t | t ∈ V ∧ e.symm t ∈ W ∧ s (e.symm t) ∈ c.source}
  let U' : Set D := {z | z ∈ U ∧ (p ∘ c.symm) z ∈ e.source ∧ f z ∈ V'}
  have hV' : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ht1 : t ∈ e.target := hVe ht.1
    have ht2 : e.symm t ∈ W := ht.2.1
    have ht3 : s (e.symm t) ∈ c.source := ht.2.2
    have he : ContinuousAt e.symm t := e.continuousAt_symm ht1
    have hsE : ContinuousAt (s ∘ e.symm) t :=
      (((hs _ ht2).contMDiffAt (hW.mem_nhds ht2)).continuousAt).comp he
    exact inter_mem (hV.mem_nhds ht.1) (inter_mem
      (he.preimage_mem_nhds (hW.mem_nhds ht2)) (hsE.preimage_mem_nhds (c.open_source.mem_nhds ht3)))
  have hU' : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hc : ContinuousAt c.symm z := c.continuousAt_symm (hUc hz.1)
    exact inter_mem (hU.mem_nhds hz.1) (inter_mem
      ((hp.continuous.continuousAt.comp hc).preimage_mem_nhds (e.open_source.mem_nhds hz.2.1))
      ((hf.contDiffAt (hU.mem_nhds hz.1)).continuousAt.preimage_mem_nhds (hV'.mem_nhds hz.2.2)))
  refine ⟨U',V',hU',hV',⟨hyV,hyw,hys⟩,fun _ h=>hUc h.1,fun _ h=>hVe h.1,
    fun _ h=>h.2.1,fun _ h=>h.2.1,fun _ h=>h.2.2,
    hf.mono (fun _ h=>h.1),hg.mono (fun _ h=>h.1),fun _ h=>h.2.2,?_,fun _ h=>hfg h.1⟩
  intro t ht
  refine ⟨hgU ht.1,?_ ,?_⟩
  · change p (c.symm (c (s (e.symm t)))) ∈ e.source
    rw [c.left_inv ht.2.2]
    have h := hps ht.2.1
    change p (s (e.symm t)) = e.symm t at h
    rw [h]
    exact e.map_target (hVe ht.1)
  · have h := hfg ht.1
    change f (g t) = t at h
    rwa [h]

end CannasHarness.Smooth.Ch22KKSChartSectionDomains
