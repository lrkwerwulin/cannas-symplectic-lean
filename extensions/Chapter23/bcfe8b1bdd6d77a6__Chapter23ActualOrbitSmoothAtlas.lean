import CannasHarness.Chapter23ActualOrbitPatch

/-! The entire original orbit, with its existing topology, is covered by
the translates of one exact graph. All overlaps are calculated in the
actual ambient manifold. Every chart has the same rank model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer

section Indexed
variable {L Y A : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

@[reducible] def indexedChartedSpace (c : A → OpenPartialHomeomorph Y L)
    (hc : ∀ y, ∃ i, y ∈ (c i).source) : ChartedSpace L Y where
  atlas := Set.range c
  chartAt y := c (hc y).choose
  mem_chart_source y := (hc y).choose_spec
  chart_mem_atlas y := ⟨(hc y).choose,rfl⟩

theorem indexedIsManifold (c : A → OpenPartialHomeomorph Y L)
    (hc : ∀ y, ∃ i, y ∈ (c i).source)
    (hs : ∀ i j, ContDiffOn ℝ ∞ ((c i).symm.trans (c j))
      ((c i).symm.trans (c j)).source) :
    @IsManifold ℝ _ L _ _ L _ 𝓘(ℝ,L) ∞ Y _ (indexedChartedSpace c hc) := by
  letI : ChartedSpace L Y := indexedChartedSpace c hc
  apply isManifold_of_contDiffOn 𝓘(ℝ,L) ∞ Y
  rintro e e' ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa only [mfld_simps] using hs i j
end Indexed

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "R" => rangeAt (orbitCoord ψ p) (chartAt D (1:G) 1)
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))
variable (B : ActualOrbitPatch ψ p H)

theorem translateOrbit_mem (g : G) (y : ψ.orbit p) : ψ.action g y.val ∈ ψ.orbit p := by
  obtain ⟨h,hh⟩ := y.property
  exact ⟨g*h,(ψ.mul g h p).trans (congrArg (ψ.action g) hh)⟩

theorem actionSlice_smooth (g : G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

def translateOrbit (g : G) : (ψ.orbit p) ≃ₜ (ψ.orbit p) where
  toFun y := ⟨ψ.action g y.val,translateOrbit_mem ψ p g y⟩
  invFun y := ⟨ψ.action g⁻¹ y.val,translateOrbit_mem ψ p g⁻¹ y⟩
  left_inv y := Subtype.ext (by change ψ.action g⁻¹ (ψ.action g y.val) = y.val
                                rw [← ψ.mul,inv_mul_cancel,ψ.one])
  right_inv y := Subtype.ext (by change ψ.action g (ψ.action g⁻¹ y.val) = y.val
                                 rw [← ψ.mul,mul_inv_cancel,ψ.one])
  continuous_toFun := ((actionSlice_smooth ψ g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((actionSlice_smooth ψ g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

def translatedOrbitChart (g : G) : OpenPartialHomeomorph (ψ.orbit p) R :=
  (translateOrbit ψ p g).symm.transOpenPartialHomeomorph (orbitBaseChart ψ p H B)

theorem translatedChart_source (g : G) (y : ψ.orbit p) :
    y ∈ (translatedOrbitChart ψ p H B g).source ↔ ψ.action g⁻¹ y.val ∈ B.W := by
  rfl

theorem translatedChart_target (g : G) :
    (translatedOrbitChart ψ p H B g).target = H.V := by
  rfl

theorem translatedChart_apply (g : G) (y : ψ.orbit p) :
    translatedOrbitChart ψ p H B g y = orbitReadout ψ p H (ψ.action g⁻¹ y.val) := rfl

theorem translatedChart_inv_val (g : G) {u : R} (hu : u ∈ H.V) :
    ((translatedOrbitChart ψ p H B g).symm u).val = ψ.action g (orbitGraphPoint ψ p H u) := by
  change ψ.action g (orbitGraphLift ψ p H B u).val = _
  rw [orbitGraphLift_val ψ p H B hu]

theorem translatedCharts_cover (y : ψ.orbit p) :
    ∃ g, y ∈ (translatedOrbitChart ψ p H B g).source := by
  obtain ⟨g,hg⟩ := y.property
  refine ⟨g,(translatedChart_source ψ p H B g y).mpr ?_⟩
  rw [← hg,← ψ.mul,inv_mul_cancel,ψ.one]
  exact B.center

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem translatedCharts_overlap_smooth (g h : G) :
    ContDiffOn ℝ ∞ ((translatedOrbitChart ψ p H B g).symm.trans (translatedOrbitChart ψ p H B h))
      ((translatedOrbitChart ψ p H B g).symm.trans (translatedOrbitChart ψ p H B h)).source := by
  let c := translatedOrbitChart ψ p H B
  let s := ((c g).symm.trans (c h)).source
  have hsV : s ⊆ H.V := by
    intro r hr
    exact (translatedChart_target ψ p H B g) ▸ hr.1
  have hm : MapsTo (fun r => ψ.action h⁻¹ (ψ.action g (orbitGraphPoint ψ p H r))) s B.W := by
    intro r hr
    have hmem := (translatedChart_source ψ p H B h ((c g).symm r)).mp hr.2
    rwa [translatedChart_inv_val ψ p H B g (hsV hr)] at hmem
  have hg := (actionSlice_smooth ψ g).comp_contMDiffOn (orbitGraphPoint_smooth ψ p H B)
  have hh := (actionSlice_smooth ψ h⁻¹).comp_contMDiffOn (hg.mono hsV)
  apply contMDiffOn_iff_contDiffOn.mp
  apply ((orbitReadout_smooth ψ p H B).comp hh hm).congr
  intro r hr
  change translatedOrbitChart ψ p H B h ((translatedOrbitChart ψ p H B g).symm r) = _
  rw [translatedChart_apply,translatedChart_inv_val ψ p H B g (hsV hr)]
  rfl
  
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
@[reducible] def actualOrbitChartedSpace : ChartedSpace R (ψ.orbit p) :=
  indexedChartedSpace (translatedOrbitChart ψ p H B) (translatedCharts_cover ψ p H B)

theorem actualOrbitIsManifold :
    @IsManifold ℝ _ R _ _ R _ 𝓘(ℝ,R) ∞ (ψ.orbit p) _ (actualOrbitChartedSpace ψ p H B) :=
  indexedIsManifold (translatedOrbitChart ψ p H B) (translatedCharts_cover ψ p H B)
    (translatedCharts_overlap_smooth ψ p H B)

theorem actualOrbit_inclusion_smooth :
    letI := actualOrbitChartedSpace ψ p H B
    ContMDiff 𝓘(ℝ,R) 𝓘(ℝ,E) ∞ (Subtype.val : ψ.orbit p → M) := by
  letI := actualOrbitChartedSpace ψ p H B
  letI := actualOrbitIsManifold ψ p H B
  intro y
  obtain ⟨g,hy⟩ := translatedCharts_cover ψ p H B y
  let c := translatedOrbitChart ψ p H B g
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,R) ∞ (ψ.orbit p) :=
    IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,R)) (n := ∞) ⟨g,rfl⟩
  have hg := (actionSlice_smooth ψ g).comp_contMDiffOn
    (orbitGraphPoint_smooth ψ p H B)
  have hsm : ContMDiffAt 𝓘(ℝ,R) 𝓘(ℝ,E) ∞
      (fun r => ψ.action g (orbitGraphPoint ψ p H r)) (c y) :=
    hg.contMDiffAt (H.openV.mem_nhds ((translatedChart_target ψ p H B g) ▸ c.map_source hy))
  have h := hsm.comp y (contMDiffAt_of_mem_maximalAtlas hc hy)
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hy] with z hz
  have hv : c z ∈ H.V := (translatedChart_target ψ p H B g) ▸ c.map_source hz
  exact (congrArg Subtype.val (c.left_inv hz)).symm.trans
    (translatedChart_inv_val ψ p H B g hv)

#print axioms translatedCharts_cover
#print axioms translatedCharts_overlap_smooth
#print axioms actualOrbitIsManifold
#print axioms actualOrbit_inclusion_smooth
end CannasHarness.Smooth.Ch23ActualOrbit
