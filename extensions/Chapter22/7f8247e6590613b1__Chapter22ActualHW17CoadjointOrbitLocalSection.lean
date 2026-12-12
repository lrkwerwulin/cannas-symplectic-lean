import CannasHarness.Chapter22ActualHW17CoadjointOrbitNativeLocalGraph

/-! An actual smooth transverse local section of the orbit map, with an
open group neighborhood, original-image coverage, and exact fiber equality.
This does not assume an orbit topology or identify that topology with the
ambient subspace topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "J" => 𝓘(ℝ,E)

abbrev OrbitHorzAt (ξ : D) (g : G) :=
  ConstantRank.rangeAt (coadjointOrbitInChart I ξ g) ((extChartAt I g) g)

/-- Local geometry expressed with the original group and its original dual,
without assuming a manifold for the orbit image. -/
structure NativeCoadjointLocalSection (ξ : D) (g : G) where
  horiz : D →L[ℝ] OrbitHorzAt I ξ g
  U : Set G
  V : Set (OrbitHorzAt I ξ g)
  openU : IsOpen U
  openV : IsOpen V
  baseMem : g ∈ U
  sectionFun : OrbitHorzAt I ξ g → G
  sectionSmooth : ContMDiffOn 𝓘(ℝ,OrbitHorzAt I ξ g) I ∞ sectionFun V
  sectionMem : MapsTo sectionFun V U
  baseExact : sectionFun (horiz (actualCoadjoint I g ξ)) = g
  sectionRight : ∀ r ∈ V, horiz (actualCoadjoint I (sectionFun r) ξ) = r
  sourceHoriz : ∀ h ∈ U, horiz (actualCoadjoint I h ξ) ∈ V
  actualFactor : ∀ h ∈ U,
    actualCoadjoint I (sectionFun (horiz (actualCoadjoint I h ξ))) ξ = actualCoadjoint I h ξ

theorem coadjointOrbit_actualLocalSection (ξ : D) (g : G) :
    Nonempty (NativeCoadjointLocalSection I ξ g) := by
  obtain ⟨d⟩ := coadjointOrbit_nativeLocalGraph I ξ g
  let χ := extChartAt I g
  let x₀ := χ g
  let p₀ := d.sourceLinear.symm x₀
  let k₀ := p₀.1
  let R := OrbitHorzAt I ξ g
  let p : D →L[ℝ] R := (ContinuousLinearMap.fst ℝ R d.complement).comp d.targetLinear.toContinuousLinearMap
  let r₀ := (d.targetLinear (coadjointOrbitInChart I ξ g x₀)).1
  let W₀ := d.chart.symm '' (d.U ×ˢ d.V)
  let W₁ := d.sourceLinear '' W₀
  let W := χ.source ∩ χ ⁻¹' W₁
  let σ : R → G := fun r => χ.symm (d.sourceLinear (d.chart.symm (k₀,r)))
  have hW0 : IsOpen W₀ :=
    d.chart.isOpen_image_symm_of_subset_target (d.openU.prod d.openV) d.targetContains
  have hW1 : IsOpen W₁ := d.sourceLinear.toHomeomorph.isOpenMap _ hW0
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have hb' : b ∈ (extChartAt I g).source := hb.1
    rw [extChartAt_source] at hb'
    have hχ : ContinuousAt χ b :=
      (contMDiffAt_extChartAt' (I := I) (n := ∞) hb').continuousAt
    exact inter_mem ((isOpen_extChartAt_source g).mem_nhds hb.1) (hχ (hW1.mem_nhds hb.2))
  have hbase : d.chart p₀ = (k₀,r₀) := by
    rw [d.chartFormula]
    rw [show d.sourceLinear p₀ = x₀ from d.sourceLinear.apply_symm_apply x₀]
  have hbaseBack : d.sourceLinear (d.chart.symm (k₀,r₀)) = x₀ := by
    rw [← hbase,d.chart.left_inv d.baseInSource]
    exact d.sourceLinear.apply_symm_apply _
  have hbaseR : p (actualCoadjoint I g ξ) = r₀ := by
    change (d.targetLinear (actualCoadjoint I g ξ)).1 =
      (d.targetLinear (actualCoadjoint I (χ.symm (χ g)) ξ)).1
    rw [χ.left_inv (mem_extChartAt_source g)]
  have hg : g ∈ W :=
    ⟨mem_extChartAt_source g,⟨d.chart.symm (k₀,r₀),⟨(k₀,r₀),⟨d.baseVert,d.baseHorz⟩,rfl⟩,hbaseBack⟩⟩
  have hσd (r : R) (hr : r ∈ d.V) :
      d.sourceLinear (d.chart.symm (k₀,r)) ∈ χ.target :=
    d.originalDomain ⟨d.baseVert,hr⟩
  have hσW : MapsTo σ d.V W := by
    intro r hr
    have h := hσd r hr
    refine ⟨χ.map_target h,?_⟩
    change χ (χ.symm (d.sourceLinear (d.chart.symm (k₀,r)))) ∈ W₁
    rw [χ.right_inv h]
    exact ⟨d.chart.symm (k₀,r),⟨(k₀,r),⟨d.baseVert,hr⟩,rfl⟩,rfl⟩
  have hσsmooth : ContMDiffOn 𝓘(ℝ,R) I ∞ σ d.V := by
    intro r hr
    have hi : ContDiffAt ℝ ∞ (fun r : R => (k₀,r)) r :=
      contDiffAt_const.prodMk contDiffAt_id
    have hkr : (k₀,r) ∈ d.U ×ˢ d.V := ⟨d.baseVert,hr⟩
    have he : ContDiffAt ℝ ∞ d.chart.symm (k₀,r) :=
      (d.inverseSmooth (k₀,r) hkr).contDiffAt ((d.openU.prod d.openV).mem_nhds hkr)
    have hP := d.sourceLinear.toContinuousLinearMap.contDiff.contDiffAt.comp r (he.comp r hi)
    have hχ := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := ∞) g (hσd r hr)).contMDiffAt
      ((isOpen_extChartAt_target g).mem_nhds (hσd r hr))
    exact (hχ.comp r hP.contMDiffAt).contMDiffWithinAt
  have hGraphσ (r : R) (hr : r ∈ d.V) :
      d.targetLinear (actualCoadjoint I (σ r) ξ) = (r,d.graph r) :=
    d.exactGraph (k₀,r) ⟨d.baseVert,hr⟩
  have hGraphW (b : G) (hb : b ∈ W) :
      ∃ w ∈ d.U ×ˢ d.V, d.targetLinear (actualCoadjoint I b ξ) = (w.2,d.graph w.2) := by
    obtain ⟨u,⟨w,hw,rfl⟩,he⟩ := hb.2
    have hh : χ.symm (d.sourceLinear (d.chart.symm w)) = b := by rw [he,χ.left_inv hb.1]
    have hf := d.exactGraph w hw
    change d.targetLinear
      (actualCoadjoint I (χ.symm (d.sourceLinear (d.chart.symm w))) ξ) = _ at hf
    rw [hh] at hf
    exact ⟨w,hw,hf⟩
  refine ⟨⟨p,W,d.V,hW,d.openV,hg,σ,hσsmooth,hσW,?_,?_,?_,?_⟩⟩
  · change σ (p (actualCoadjoint I g ξ)) = g
    rw [hbaseR]
    change χ.symm (d.sourceLinear (d.chart.symm (k₀,r₀))) = g
    rw [hbaseBack,χ.left_inv (mem_extChartAt_source g)]
  · intro r hr
    exact congrArg Prod.fst (hGraphσ r hr)
  · intro h hh
    obtain ⟨w,hw,hf⟩ := hGraphW h hh
    have he : p (actualCoadjoint I h ξ) = w.2 := congrArg Prod.fst hf
    exact he.symm ▸ hw.2
  · intro h hh
    obtain ⟨w,hw,hf⟩ := hGraphW h hh
    have he : p (actualCoadjoint I h ξ) = w.2 := congrArg Prod.fst hf
    change actualCoadjoint I (σ (p (actualCoadjoint I h ξ))) ξ = _
    rw [he]
    apply d.targetLinear.injective
    exact (hGraphσ w.2 hw.2).trans hf.symm

#print axioms coadjointOrbit_actualLocalSection
end CannasHarness.Smooth.Ch22HW17.NativeGroup
