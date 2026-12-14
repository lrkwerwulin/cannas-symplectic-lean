import CannasHarness.Chapter23ActualOrbitSmoothAtlas

/-! Smooth structure on the genuine left-coset quotient with its
existing topology. The actual quotient projection is independently
checked as a smooth map from the given Lie group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch23ActualOrbit
open Ch22HW17.ConstantRank Ch22OrbitStabilizer

section Transport
variable {L V X Y : Type*}
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace V X] [ChartedSpace L Y]

theorem smooth_of_smooth_chart_reads (f : X → Y) (hf : Continuous f)
    (h : ∀ x, ∃ (c : OpenPartialHomeomorph Y L), c ∈ IsManifold.maximalAtlas 𝓘(ℝ,L) ∞ Y ∧
      f x ∈ c.source ∧ ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,L) ∞ (c ∘ f) x) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,L) ∞ f := by
  intro x
  obtain ⟨c,hc,hmem,hs⟩ := h x
  have hh := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hmem)).comp x hs
  apply hh.congr_of_eventuallyEq
  filter_upwards [(c.open_source.preimage hf).mem_nhds hmem] with y hy
  exact (c.left_inv hy).symm
end Transport

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (p : M)
local notation "R" => rangeAt (orbitCoord ψ p) (chartAt D (1:G) 1)
local notation "Q" => G ⧸ ψ.stabilizer p
local notation "O" => ψ.orbit p
variable (H : LocalRankGraph (orbitCoord ψ p) (orbitCoordDomain ψ p) (chartAt D (1:G) 1))
variable (B : ActualOrbitPatch ψ p H)
local notation "cosHomeo" => compactOrbitHomeomorph ψ p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def actualCosetChart (g : G) : OpenPartialHomeomorph Q R :=
  (cosHomeo).transOpenPartialHomeomorph (translatedOrbitChart ψ p H B g)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualCosetCharts_cover (q : Q) : ∃ g, q ∈ (actualCosetChart ψ p H B g).source :=
  translatedCharts_cover ψ p H B (cosHomeo q)

theorem actualCosetCharts_overlap_smooth (g h : G) :
    ContDiffOn ℝ ∞ ((actualCosetChart ψ p H B g).symm.trans (actualCosetChart ψ p H B h))
      ((actualCosetChart ψ p H B g).symm.trans (actualCosetChart ψ p H B h)).source := by
  let c := translatedOrbitChart ψ p H B
  let cs := actualCosetChart ψ p H B
  have eq : ((cs g).symm.trans (cs h)).source = ((c g).symm.trans (c h)).source := by
    ext x
    change (x ∈ (c g).target ∧ cosHomeo ((cosHomeo).symm ((c g).symm x)) ∈ (c h).source) ↔
      (x ∈ (c g).target ∧ (c g).symm x ∈ (c h).source)
    rw [Homeomorph.apply_symm_apply]
  change ContDiffOn ℝ ∞ ((cs g).symm.trans (cs h)) _
  rw [eq]
  apply (translatedCharts_overlap_smooth ψ p H B g h).congr
  intro x _
  change c h (cosHomeo ((cosHomeo).symm ((c g).symm x))) = c h ((c g).symm x)
  rw [Homeomorph.apply_symm_apply]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
@[reducible] def actualCosetChartedSpace : ChartedSpace R Q :=
  indexedChartedSpace (actualCosetChart ψ p H B) (actualCosetCharts_cover ψ p H B)

theorem actualCosetIsManifold :
    @IsManifold ℝ _ R _ _ R _ 𝓘(ℝ,R) ∞ Q _ (actualCosetChartedSpace ψ p H B) :=
  indexedIsManifold (actualCosetChart ψ p H B) (actualCosetCharts_cover ψ p H B)
    (actualCosetCharts_overlap_smooth ψ p H B)

def actualCompactOrbitDiffeomorph :
    letI := actualOrbitChartedSpace ψ p H B
    letI := actualCosetChartedSpace ψ p H B
    Q ≃ₘ⟮𝓘(ℝ,R),𝓘(ℝ,R)⟯ O := by
  letI := actualOrbitChartedSpace ψ p H B
  letI := actualCosetChartedSpace ψ p H B
  letI := actualOrbitIsManifold ψ p H B
  letI := actualCosetIsManifold ψ p H B
  refine { toEquiv := (cosHomeo).toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply smooth_of_smooth_chart_reads (cosHomeo : Q → O) (cosHomeo).continuous
    intro x
    obtain ⟨g,hg⟩ := actualCosetCharts_cover ψ p H B x
    refine ⟨translatedOrbitChart ψ p H B g,IsManifold.subset_maximalAtlas ⟨g,rfl⟩,hg,?_⟩
    exact contMDiffAt_of_mem_maximalAtlas (e := actualCosetChart ψ p H B g)
      (IsManifold.subset_maximalAtlas ⟨g,rfl⟩) hg
  · apply smooth_of_smooth_chart_reads ((cosHomeo).symm : O → Q) (cosHomeo).symm.continuous
    intro y
    obtain ⟨g,hg⟩ := translatedCharts_cover ψ p H B y
    have hm : (cosHomeo).symm y ∈ (actualCosetChart ψ p H B g).source := by
      change cosHomeo ((cosHomeo).symm y) ∈ (translatedOrbitChart ψ p H B g).source
      rwa [Homeomorph.apply_symm_apply]
    refine ⟨actualCosetChart ψ p H B g,IsManifold.subset_maximalAtlas ⟨g,rfl⟩,hm,?_⟩
    have he : (actualCosetChart ψ p H B g) ∘ (cosHomeo).symm =
        (translatedOrbitChart ψ p H B g : O → R) := by
      funext z
      change translatedOrbitChart ψ p H B g (cosHomeo ((cosHomeo).symm z)) = _
      rw [Homeomorph.apply_symm_apply]
    rw [he]
    exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨g,rfl⟩) hg

theorem actualCompactOrbitDiffeomorph_mk (g : G) :
    ((actualCompactOrbitDiffeomorph ψ p H B) (QuotientGroup.mk g)).val = ψ.action g p :=
  compactOrbitHomeomorph_apply_mk ψ p g

theorem actualCosetProjection_smooth :
    letI := actualCosetChartedSpace ψ p H B
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,R) ∞ (QuotientGroup.mk : G → Q) := by
  letI := actualCosetChartedSpace ψ p H B
  letI := actualCosetIsManifold ψ p H B
  apply smooth_of_smooth_chart_reads (QuotientGroup.mk : G → Q) (QuotientGroup.continuous_mk)
  intro x
  obtain ⟨g,hg⟩ := actualCosetCharts_cover ψ p H B (QuotientGroup.mk x)
  refine ⟨actualCosetChart ψ p H B g,IsManifold.subset_maximalAtlas ⟨g,rfl⟩,hg,?_⟩
  let f : G → M := fun y => ψ.action g⁻¹ (ψ.action y p)
  have hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f :=
    (actionSlice_smooth ψ g⁻¹).comp
      (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const))
  have hm : f x ∈ B.W := by
    change cosHomeo (QuotientGroup.mk x) ∈ (translatedOrbitChart ψ p H B g).source at hg
    exact (translatedChart_source ψ p H B g _).mp hg
  have hs := ((orbitReadout_smooth ψ p H B).contMDiffAt (B.openW.mem_nhds hm)).comp x (hf x)
  exact hs

#print axioms smooth_of_smooth_chart_reads
#print axioms actualCosetIsManifold
#print axioms actualCompactOrbitDiffeomorph
#print axioms actualCompactOrbitDiffeomorph_mk
#print axioms actualCosetProjection_smooth
end CannasHarness.Smooth.Ch23ActualOrbit
