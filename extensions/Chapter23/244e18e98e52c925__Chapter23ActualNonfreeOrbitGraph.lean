import CannasHarness.Chapter23ActualOrbitChartRankBridge

/-! The orbit chart is taken in the *literal ambient manifold*: the
small parameter patch is open in the actual compact orbit via the
nonfree homogeneous-space homeomorphism, so no additional orbit sheets
inside that neighborhood can have been lost from the local graph. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "a" => chartAt D (1:G)
local notation "b" => chartAt E p
local notation "x₀" => a 1
local notation "R" => rangeAt (orbitCoord ψ p) x₀
local notation "K" => kernelAt (orbitCoord ψ p) x₀
local notation "Data" => LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) x₀
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))

def orbitGraphWindow : Set G :=
  (a).source ∩ a ⁻¹' (H.sourceLinear.symm ⁻¹'
    (H.chart.source ∩ H.chart ⁻¹' (H.U ×ˢ H.V)))

theorem orbitGraphWindow_open : IsOpen (orbitGraphWindow ψ p H) :=
  (a).continuousOn.isOpen_inter_preimage (a).open_source
    ((H.chart.continuousOn.isOpen_inter_preimage H.chart.open_source
      (H.openU.prod H.openV)).preimage H.sourceLinear.symm.continuous)

theorem orbitGraphWindow_one : (1:G) ∈ orbitGraphWindow ψ p H := by
  refine ⟨mem_chart_source D _,H.baseInSource,?_⟩
  change H.chart (H.sourceLinear.symm x₀) ∈ H.U ×ˢ H.V
  rw [H.chartFormula,H.sourceLinear.apply_symm_apply]
  exact ⟨H.baseVert,H.baseHorz⟩

def graphCoords (r : R) : E := H.targetLinear.symm (r,H.graph r)

theorem graphCoords_smooth : ContDiffOn ℝ ∞ (graphCoords ψ p H) H.V :=
  H.targetLinear.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk H.graphSmooth)

theorem graphCoords_readout (r : R) : (H.targetLinear (graphCoords ψ p H r)).1 = r := by
  exact congrArg Prod.fst (H.targetLinear.apply_symm_apply (r,H.graph r))

/- Move along the actual group chart, not in a proxy orbit. -/
def groupParam (w : K × R) : G := (a).symm (H.sourceLinear (H.chart.symm w))

theorem groupParam_mem (w : K × R) (hw : w ∈ H.U ×ˢ H.V) :
    groupParam ψ p H w ∈ orbitGraphWindow ψ p H := by
  have hO : H.sourceLinear (H.chart.symm w) ∈ orbitCoordDomain ψ p := H.originalDomain hw
  have ht := H.targetContains hw
  refine ⟨(a).map_target hO.1,?_⟩
  change H.sourceLinear.symm (a ((a).symm (H.sourceLinear (H.chart.symm w)))) ∈
    H.chart.source ∩ H.chart ⁻¹' (H.U ×ˢ H.V)
  rw [(a).right_inv hO.1,H.sourceLinear.symm_apply_apply]
  refine ⟨H.chart.map_target ht,?_⟩
  change H.chart (H.chart.symm w) ∈ H.U ×ˢ H.V
  rwa [H.chart.right_inv ht]

theorem groupParam_orbit (w : K × R) (hw : w ∈ H.U ×ˢ H.V) :
    ψ.action (groupParam ψ p H w) p ∈ (b).source ∧
    b (ψ.action (groupParam ψ p H w) p) = graphCoords ψ p H w.2 := by
  have hO : H.sourceLinear (H.chart.symm w) ∈ orbitCoordDomain ψ p := H.originalDomain hw
  refine ⟨hO.2,H.targetLinear.injective ?_⟩
  change H.targetLinear (orbitCoord ψ p (H.sourceLinear (H.chart.symm w))) =
    H.targetLinear (H.targetLinear.symm (w.2,H.graph w.2))
  rw [H.targetLinear.apply_symm_apply]
  exact H.exactGraph w hw

theorem orbitWindow_graphExact :
    b '' ((fun g => ψ.action g p) '' orbitGraphWindow ψ p H) = graphCoords ψ p H '' H.V := by
  ext y
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    let v := H.sourceLinear.symm (a g)
    let w := H.chart v
    have hv : v ∈ H.chart.source := hg.2.1
    have hw : w ∈ H.U ×ˢ H.V := hg.2.2
    have h : groupParam ψ p H w = g := by
      change (a).symm (H.sourceLinear (H.chart.symm (H.chart v))) = g
      rw [H.chart.left_inv hv,H.sourceLinear.apply_symm_apply,(a).left_inv hg.1]
    have ee := (groupParam_orbit ψ p H w hw).2
    rw [h] at ee
    exact ⟨w.2,hw.2,ee.symm⟩
  · rintro ⟨r,hr,rfl⟩
    let w : K × R := ((H.sourceLinear.symm x₀).1,r)
    have hw : w ∈ H.U ×ˢ H.V := ⟨H.baseVert,hr⟩
    exact ⟨ψ.action (groupParam ψ p H w) p,⟨_,groupParam_mem ψ p H w hw,rfl⟩,
      (groupParam_orbit ψ p H w hw).2⟩

theorem orbitWindow_image_in_chart :
    ((fun g => ψ.action g p) '' orbitGraphWindow ψ p H) ⊆ (b).source := by
  rintro y ⟨g,hg,rfl⟩
  let v := H.sourceLinear.symm (a g)
  have hv : v ∈ H.chart.source := hg.2.1
  have hw : H.chart v ∈ H.U ×ˢ H.V := hg.2.2
  have hO : H.sourceLinear (H.chart.symm (H.chart v)) ∈ orbitCoordDomain ψ p :=
    H.originalDomain hw
  rw [H.chart.left_inv hv,H.sourceLinear.apply_symm_apply] at hO
  have hm := hO.2
  change ψ.action ((a).symm (a g)) p ∈ (b).source at hm
  rwa [(a).left_inv hg.1] at hm

variable [CompactSpace G] [T2Space M]
theorem actualOrbit_representedByGraph [LieGroup 𝓘(ℝ,D) ∞ G] :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ (b).source ∧
      b '' (W ∩ ψ.orbit p) = graphCoords ψ p H '' H.V := by
  letI : ContinuousMul G := ⟨(show ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞
    (fun x : G × G => x.1*x.2) from contMDiff_mul 𝓘(ℝ,D) ∞).continuous⟩
  let Q := G ⧸ ψ.stabilizer p
  let q : G → Q := QuotientGroup.mk
  let e := compactOrbitHomeomorph ψ p
  let U := orbitGraphWindow ψ p H
  let S := e '' (q '' U)
  have hop : IsOpen S := e.isOpenMap _ (QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
    (orbitGraphWindow_open ψ p H))
  let val : ψ.orbit p → M := Subtype.val
  have eqImage : val '' S = (fun g => ψ.action g p) '' U := by
    rw [← Set.image_comp,← Set.image_comp]
    exact congrArg (fun f : G → M => f '' U)
      (funext (compactOrbitHomeomorph_apply_mk ψ p))
  have hrange : range val = ψ.orbit p := Subtype.range_coe
  obtain ⟨W,hW,he⟩ := (IsInducing.subtypeVal.image_eq_isOpen_inter_range hop :
    ∃ W, IsOpen W ∧ val '' S = W ∩ range val)
  rw [hrange] at he
  have hone : p ∈ val '' S := by
    rw [eqImage]
    exact ⟨1,orbitGraphWindow_one ψ p H,ψ.one p⟩
  have hsub : W ∩ ψ.orbit p ⊆ (b).source :=
    he ▸ eqImage.symm ▸ orbitWindow_image_in_chart ψ p H
  refine ⟨W ∩ (b).source,hW.inter (b).open_source,⟨(he ▸ hone).1,mem_chart_source E p⟩,
    inter_subset_right,?_⟩
  have hEq : (W ∩ (b).source) ∩ ψ.orbit p = W ∩ ψ.orbit p := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hsub h⟩,h.2⟩⟩
  rw [hEq,← he,eqImage]
  exact orbitWindow_graphExact ψ p H

#print axioms orbitGraphWindow_open
#print axioms orbitGraphWindow_one
#print axioms graphCoords_smooth
#print axioms graphCoords_readout
#print axioms groupParam_orbit
#print axioms orbitWindow_graphExact
#print axioms actualOrbit_representedByGraph
end CannasHarness.Smooth.Ch23ActualOrbit
