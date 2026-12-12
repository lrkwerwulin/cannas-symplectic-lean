import CannasHarness.Chapter23FreeCompactNativeSlices
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23FreeCompact
open Ch23ProperSlice
section Chosen
variable {D G E X H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [MulAction G X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)
/-- The chosen ACTUAL quotient chart directly supplies its actual smooth
principal trivialization; no arbitrary compatible-chart supplier is needed.
This narrows the historical MWM generic calculation rather than importing
its unused symplectic reduction branch. -/
theorem chosenOrbitBundleTrivialization
    (s : ∀ b : B, NativeOrbitChartData D G E X H b)
    (b : B)
    (hv : ∀ (g : G) (w : (s b).K), w ∈ (s b).chart.target →
      (s b).product (g,w) = g • (s b).product (1,w)) :
    letI := nativeOrbitQuotientChartedSpace s
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ t : OpenPartialHomeomorph X (B × G),
      t.source = π ⁻¹' U ∧ t.target = U ×ˢ (univ : Set G) ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ t t.source ∧
      ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ t.symm t.target ∧
      (∀ p ∈ t.source, (t p).1 = π p) ∧
      ∀ (p : X), p ∈ t.source → ∀ g : G, (t (g • p)).2 = g * (t p).2 := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  let v := s b
  let c := v.chart
  let d := v.product
  let r := recodeOrbitChart v.A c
  have hrF : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ r r.source := by
    change ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (chartAt H b) (chartAt H b).source
    exact contMDiffOn_chart
  have hrI : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ r.symm r.target := by
    change ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (chartAt H b).symm (chartAt H b).target
    exact contMDiffOn_chart_symm
  have hcF : ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,v.K) ∞ c c.source := by
    have hh := v.A.contDiff.contMDiff.comp_contMDiffOn hrF
    rw [recodeOrbitChart_source] at hh
    apply hh.congr
    intro x _
    exact (v.A.apply_symm_apply (c x)).symm
  have hcI : ContMDiffOn 𝓘(ℝ,v.K) 𝓘(ℝ,H) ∞ c.symm c.target := by
    have hh := hrI.comp v.A.symm.contDiff.contMDiff.contMDiffOn
      (fun x (hx : x ∈ c.target) ↦ by
        rw [recodeOrbitChart_target]
        change v.A (v.A.symm x) ∈ c.target
        rwa [v.A.apply_symm_apply])
    apply hh.congr
    intro x _
    change c.symm x = c.symm (v.A (v.A.symm x))
    rw [v.A.apply_symm_apply]
  let l : OpenPartialHomeomorph (G × v.K) (B × G) :=
    (Homeomorph.prodComm G v.K).toOpenPartialHomeomorph.trans
      (c.symm.prod (OpenPartialHomeomorph.refl G))
  let t := d.symm.trans l
  have hls : l.source = univ ×ˢ c.target := by
    ext ⟨g,w⟩
    constructor
    · rintro ⟨_, hw,_⟩
      exact ⟨mem_univ _,hw⟩
    · rintro ⟨_,hw⟩
      exact ⟨mem_univ _,hw,mem_univ _⟩
  have hlt : l.target = c.source ×ˢ (univ : Set G) := by
    ext ⟨q,g⟩
    constructor
    · exact fun h ↦ h.1
    · exact fun h ↦ ⟨h,mem_univ _⟩
  have ht : t.source = d.target := by
    ext x
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx,?_⟩
      change d.symm x ∈ l.source
      rw [hls,← v.sourceProduct]
      exact d.map_target hx
  have htt : t.target = c.source ×ˢ (univ : Set G) := by
    rw [OpenPartialHomeomorph.trans_target,hlt]
    ext x
    constructor
    · exact fun h ↦ h.1
    · intro hx
      refine ⟨hx,?_⟩
      change l.symm x ∈ d.source
      rw [v.sourceProduct]
      exact ⟨mem_univ _,c.map_source hx.1⟩
  have hId : ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (id : G → G) univ :=
    contMDiff_id.contMDiffOn
  have hlF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ l l.source := by
    have hp : ContMDiff
        (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) (𝓘(ℝ,v.K).prod 𝓘(ℝ,D)) ∞
        (Prod.swap : G × v.K → v.K × G) := contMDiff_snd.prodMk contMDiff_fst
    have hh := hcI.prodMap hId
    exact hh.comp hp.contMDiffOn (fun x hx ↦ by
      rw [hls] at hx
      exact ⟨hx.2,mem_univ _⟩)
  have hlI : ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) ∞ l.symm l.target := by
    have hp : ContMDiff (𝓘(ℝ,v.K).prod 𝓘(ℝ,D)) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) ∞
        (Prod.swap : v.K × G → G × v.K) := contMDiff_snd.prodMk contMDiff_fst
    rw [hlt]
    exact hp.comp_contMDiffOn (hcF.prodMap hId)
  have htF : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,H).prod 𝓘(ℝ,D)) ∞ t t.source :=
    hlF.comp (v.smoothProductInv.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have htI : ContMDiffOn (𝓘(ℝ,H).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ t.symm t.target :=
    v.smoothProduct.comp (hlI.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  refine ⟨c.source,c.open_source,v.center,t,ht.trans v.preimageChart.symm,htt,htF,htI,?_,?_⟩
  · intro x hx
    have hxd : x ∈ d.target := ht ▸ hx
    change c.symm (d.symm x).2 = π x
    rw [← v.read x hxd]
    have hx' : π x ∈ c.source := by
      change x ∈ π ⁻¹' c.source
      exact v.preimageChart.symm ▸ hxd
    exact c.left_inv hx'
  · intro x hx g
    have hxd : x ∈ d.target := ht ▸ hx
    let p := d.symm x
    have hp := d.map_target hxd
    have hw : p.2 ∈ c.target := (v.sourceProduct ▸ hp).2
    have hg : (g * p.1,p.2) ∈ d.source := v.sourceProduct.symm ▸ ⟨mem_univ _,hw⟩
    have heq : d (g * p.1,p.2) = g • x := by
      have h₁ : d p = p.1 • d (1,p.2) := hv p.1 p.2 hw
      have h₂ : d p = x := d.right_inv hxd
      exact (hv (g * p.1) p.2 hw).trans ((mul_smul _ _ _).trans
        (congrArg (g • ·) (h₁.symm.trans h₂)))
    change (d.symm (g • x)).1 = g * p.1
    rw [← heq, d.left_inv hg]


#print axioms chosenOrbitBundleTrivialization
end Chosen
end CannasHarness.Smooth.Ch23FreeCompact
