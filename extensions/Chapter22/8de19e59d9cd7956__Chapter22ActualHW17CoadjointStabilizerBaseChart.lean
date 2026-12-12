import CannasHarness.Chapter22ActualHW17CoadjointOrbitNativeLocalGraph

/-! The actual stabilizer subgroup near its identity is the vertical
slice of the correctly normalized original orbit map. Build the native
open partial homeomorphism on the actual subgroup subtype, with both
directions smooth in the ambient group. -/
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
local notation "St[" η "]" => (actualCoadjointStabilizer (G := G) I η : Type _)

abbrev stabilizerHorzKernelAtOne (ξ : D) :=
  ConstantRank.kernelAt (coadjointOrbitInChart I ξ (1 : G)) ((extChartAt I (1 : G)) (1 : G))

local notation "K[" η "]" => stabilizerHorzKernelAtOne (G := G) I η
local notation "J[" η "]" => 𝓘(ℝ,K[η])

structure NativeStabilizerBaseChart (ξ : D) where
  chart : OpenPartialHomeomorph St[ξ] K[ξ]
  baseMem : (1 : St[ξ]) ∈ chart.source
  ambientSource : Set G
  ambientOpen : IsOpen ambientSource
  exactSource : chart.source = Subtype.val ⁻¹' ambientSource
  ambientForward : G → K[ξ]
  agreeForward : ∀ x ∈ chart.source, ambientForward x.val = chart x
  smoothForward : ContMDiffOn I J[ξ] ∞ ambientForward ambientSource
  smoothInverse : ContMDiffOn J[ξ] I ∞ (fun k => (chart.symm k : G)) chart.target

theorem actualNativeStabilizerBaseChart (ξ : D) : Nonempty (NativeStabilizerBaseChart (G := G) I ξ) := by
  classical
  obtain ⟨d⟩ := coadjointOrbit_nativeLocalGraph I ξ (1 : G)
  let χ := extChartAt I (1 : G)
  let u₀ := χ (1 : G)
  let z₀ := d.sourceLinear.symm u₀
  let v₀ := (d.targetLinear (coadjointOrbitInChart I ξ (1 : G) u₀)).1
  let K := K[ξ]
  let L := ConstantRank.rangeAt (coadjointOrbitInChart I ξ (1 : G)) u₀
  let T := d.U ×ˢ d.V
  let W0 := d.chart.symm '' T
  let W1 := d.sourceLinear '' W0
  let W := χ.source ∩ χ ⁻¹' W1
  let F : G → K := fun g => (d.sourceLinear.symm (χ g)).1
  let B : K → G := fun k => χ.symm (d.sourceLinear (d.chart.symm (k,v₀)))
  have hW0 : IsOpen W0 := d.chart.isOpen_image_symm_of_subset_target
    (d.openU.prod d.openV) d.targetContains
  have hW1 : IsOpen W1 := d.sourceLinear.toHomeomorph.isOpenMap _ hW0
  have hxχ (g : G) (hg : g ∈ W) : ContMDiffAt I 𝓘(ℝ,E) ∞ χ g := by
    have h : g ∈ (extChartAt I (1 : G)).source := hg.1
    rw [extChartAt_source] at h
    exact contMDiffAt_extChartAt' (I := I) h
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    exact inter_mem ((isOpen_extChartAt_source (1 : G)).mem_nhds hg.1)
      ((hxχ g hg).continuousAt (hW1.mem_nhds hg.2))
  have hz0 : d.chart z₀ = (z₀.1,v₀) := by
    rw [d.chartFormula,show d.sourceLinear z₀ = u₀ from d.sourceLinear.apply_symm_apply u₀]
  have hbase : d.sourceLinear (d.chart.symm (z₀.1,v₀)) = u₀ := by
    rw [← hz0,d.chart.left_inv d.baseInSource]
    exact d.sourceLinear.apply_symm_apply _
  have h1W : (1 : G) ∈ W :=
    ⟨mem_extChartAt_source _,⟨d.chart.symm (z₀.1,v₀),⟨(z₀.1,v₀),⟨d.baseVert,d.baseHorz⟩,rfl⟩,hbase⟩⟩
  have hv0 : v₀ = (d.targetLinear ξ).1 := by
    change (d.targetLinear (actualCoadjoint I (χ.symm (χ (1 : G))) ξ)).1 = _
    rw [χ.left_inv (mem_extChartAt_source _),actualCoadjoint_one]
  have hξGraph : d.targetLinear ξ = (v₀,d.graph v₀) := by
    have h := d.exactGraph (z₀.1,v₀) ⟨d.baseVert,d.baseHorz⟩
    rw [hbase] at h
    change d.targetLinear (actualCoadjoint I (χ.symm (χ (1 : G))) ξ) = _ at h
    rwa [χ.left_inv (mem_extChartAt_source _),actualCoadjoint_one] at h
  have hBdom (k : K) (hk : k ∈ d.U) : d.sourceLinear (d.chart.symm (k,v₀)) ∈ χ.target :=
    d.originalDomain ⟨hk,d.baseHorz⟩
  have hBstab (k : K) (hk : k ∈ d.U) : B k ∈ actualCoadjointStabilizer (G := G) I ξ := by
    rw [actualCoadjointStabilizer_mem]
    apply d.targetLinear.injective
    exact (d.exactGraph (k,v₀) ⟨hk,d.baseHorz⟩).trans hξGraph.symm
  have hBW (k : K) (hk : k ∈ d.U) : B k ∈ W := by
    refine ⟨χ.map_target (hBdom k hk),?_⟩
    change χ (χ.symm (d.sourceLinear (d.chart.symm (k,v₀)))) ∈ W1
    rw [χ.right_inv (hBdom k hk)]
    exact ⟨d.chart.symm (k,v₀),⟨(k,v₀),⟨hk,d.baseHorz⟩,rfl⟩,rfl⟩
  have hFB (k : K) (hk : k ∈ d.U) : F (B k) = k := by
    have hkv : (k,v₀) ∈ T := ⟨hk,d.baseHorz⟩
    have he := d.chart.right_inv (d.targetContains hkv)
    have he' : d.chart (d.chart.symm (k,v₀)) = (k,v₀) := he
    rw [d.chartFormula] at he'
    change (d.sourceLinear.symm (χ (χ.symm (d.sourceLinear (d.chart.symm (k,v₀)))))).1 = _
    rw [χ.right_inv (hBdom k hk),d.sourceLinear.symm_apply_apply]
    exact congrArg (fun z : K × L => z.1) he'
  have hFsource (g : St[ξ]) (hg : g.val ∈ W) : F g.val ∈ d.U ∧ B (F g.val) = g.val := by
    obtain ⟨u,⟨w,hw,rfl⟩,he⟩ := hg.2
    have hwg : χ.symm (d.sourceLinear (d.chart.symm w)) = g.val :=
      (congrArg χ.symm he).trans (χ.left_inv hg.1)
    have hf := d.exactGraph w hw
    change d.targetLinear (actualCoadjoint I (χ.symm (d.sourceLinear (d.chart.symm w))) ξ) = _ at hf
    rw [hwg,(actualCoadjointStabilizer_mem I ξ g.val).mp g.property] at hf
    have hhor : w.2 = v₀ := (congrArg Prod.fst hf).symm.trans hv0.symm
    have hq : d.chart (d.chart.symm w) = w := d.chart.right_inv (d.targetContains hw)
    have hfst : (d.chart (d.chart.symm w)).1 = w.1 := congrArg (fun z : K × L => z.1) hq
    rw [d.chartFormula] at hfst
    have hVert : F g.val = w.1 := by
      change (d.sourceLinear.symm (χ g.val)).1 = _
      rw [← he,d.sourceLinear.symm_apply_apply]
      exact hfst
    refine ⟨hVert.symm ▸ hw.1,?_⟩
    rw [hVert]
    have hpair : (w.1,v₀) = w := Prod.ext rfl hhor.symm
    change χ.symm (d.sourceLinear (d.chart.symm (w.1,v₀))) = _
    rw [hpair,hwg]
  have hFs : ContMDiffOn I J[ξ] ∞ F W := by
    intro g hg
    let A : E →L[ℝ] K := (ContinuousLinearMap.fst ℝ K L).comp d.sourceLinear.symm.toContinuousLinearMap
    have h := (A.contDiff (n := ∞)).contMDiff.contMDiffAt.comp g (hxχ g hg)
    exact h.contMDiffWithinAt
  have hBs : ContMDiffOn J[ξ] I ∞ B d.U := by
    intro k hk
    have hkv : (k,v₀) ∈ T := ⟨hk,d.baseHorz⟩
    have hi : ContDiffAt ℝ ∞ (fun k : K => (k,v₀)) k :=
      contDiffAt_id.prodMk contDiffAt_const
    have he := (d.inverseSmooth _ hkv).contDiffAt ((d.openU.prod d.openV).mem_nhds hkv)
    have hA := d.sourceLinear.toContinuousLinearMap.contDiff.contDiffAt.comp k (he.comp k hi)
    have hχ := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := ∞) (1 : G) (hBdom k hk)).contMDiffAt
      ((isOpen_extChartAt_target (1 : G)).mem_nhds (hBdom k hk))
    exact (hχ.comp k hA.contMDiffAt).contMDiffWithinAt
  let s : K → St[ξ] := fun k => if h : k ∈ d.U then ⟨B k,hBstab k h⟩ else 1
  have hs (k : K) (hk : k ∈ d.U) : (s k).val = B k := by simp [s,hk]
  let e : OpenPartialHomeomorph St[ξ] K :=
    { toFun := fun g => F g.val
      invFun := s
      source := Subtype.val ⁻¹' W
      target := d.U
      map_source' := by intro g hg; exact (hFsource g hg).1
      map_target' := by intro k hk; change (s k).val ∈ W; rw [hs k hk]; exact hBW k hk
      left_inv' := by
        intro g hg
        apply Subtype.ext
        exact (hs _ (hFsource g hg).1).trans (hFsource g hg).2
      right_inv' := by
        intro k hk
        rw [hs k hk,hFB k hk]
      open_source := hW.preimage continuous_subtype_val
      open_target := d.openU
      continuousOn_toFun := hFs.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (hBs.continuousOn.congr hs) }
  exact ⟨⟨e,h1W,W,hW,rfl,F,fun _ _ => rfl,hFs,hBs.congr hs⟩⟩

#print axioms actualNativeStabilizerBaseChart
end CannasHarness.Smooth.Ch22HW17.NativeGroup
