import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09TransportedAtlas
variable {E K A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace A] [TopologicalSpace B] [ChartedSpace K B]

def chart (h : A ≃ₜ B) (e : E ≃L[ℝ] K) (x : A) : OpenPartialHomeomorph A E :=
  (h.toOpenPartialHomeomorph.trans (chartAt K (h x))).trans
    e.symm.toHomeomorph.toOpenPartialHomeomorph

theorem chart_source (h : A ≃ₜ B) (e : E ≃L[ℝ] K) (x : A) :
    (chart h e x).source=h ⁻¹' (chartAt K (h x)).source := by
  ext y
  simp [chart]

theorem chart_target (h : A ≃ₜ B) (e : E ≃L[ℝ] K) (x : A) :
    (chart h e x).target=e ⁻¹' (chartAt K (h x)).target := by
  ext z
  simp [chart]

theorem chart_apply (h : A ≃ₜ B) (e : E ≃L[ℝ] K) (x y : A) :
    chart h e x y=e.symm (chartAt K (h x) (h y)) := rfl

theorem chart_symm (h : A ≃ₜ B) (e : E ≃L[ℝ] K) (x : A) (z : E) :
    (chart h e x).symm z=h.symm ((chartAt K (h x)).symm (e z)) := rfl

/-- Pull back the actual atlas through a proved homeomorphism and a
fixed continuous linear model equivalence; no topology is changed. -/
@[implicit_reducible]
def chartedSpace (h : A ≃ₜ B) (e : E ≃L[ℝ] K) : ChartedSpace E A where
  atlas := range (chart h e)
  chartAt := chart h e
  mem_chart_source x := by rw [chart_source]; exact mem_chart_source K (h x)
  chart_mem_atlas x := mem_range_self x

theorem manifold [IsManifold 𝓘(ℝ,K) ∞ B] (h : A ≃ₜ B) (e : E ≃L[ℝ] K) :
    letI := chartedSpace h e
    IsManifold 𝓘(ℝ,E) ∞ A := by
  letI := chartedSpace h e
  apply isManifold_of_contDiffOn 𝓘(ℝ,E) ∞ A
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let c := chartAt K (h x)
  let d := chartAt K (h y)
  have hCD : ContDiffOn ℝ ∞ (fun z : K => d (c.symm z)) (c.target ∩ c.symm ⁻¹' d.source) := by
    simpa only [contDiffPregroupoid,mfld_simps,Function.comp_def] using
      ((contDiffGroupoid ∞ 𝓘(ℝ,K)).compatible (chart_mem_atlas K (h x)) (chart_mem_atlas K (h y))).1
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,preimage_id,range_id,inter_univ]
  change ContDiffOn ℝ ∞ (fun z : E => chart h e y ((chart h e x).symm z))
    ((chart h e x).target ∩ (chart h e x).symm ⁻¹' (chart h e y).source)
  have hMaps : MapsTo (e : E → K)
      ((chart h e x).target ∩ (chart h e x).symm ⁻¹' (chart h e y).source)
      (c.target ∩ c.symm ⁻¹' d.source) := by
    intro z hz
    constructor
    · have ht := hz.1
      rwa [chart_target] at ht
    · have hs := hz.2
      rw [chart_source] at hs
      change h ((chart h e x).symm z)∈d.source at hs
      rwa [chart_symm,h.apply_symm_apply] at hs
  have hs := e.symm.contDiff.comp_contDiffOn (hCD.comp e.contDiff.contDiffOn hMaps)
  apply hs.congr
  intro z _
  rw [chart_apply,chart_symm,h.apply_symm_apply]
  rfl

theorem smooth_forward (h : A ≃ₜ B) (e : E ≃L[ℝ] K) :
    letI := chartedSpace h e
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ h := by
  letI := chartedSpace h e
  intro x
  rw [contMDiffAt_iff]
  refine ⟨h.continuous.continuousAt,?_⟩
  have hs : ContDiffAt ℝ ∞ ((chartAt K (h x)) ∘ h ∘ (chart h e x).symm) (chart h e x x) := by
    apply e.contDiff.contDiffAt.congr_of_eventuallyEq
    have hn : ∀ᶠ z : E in 𝓝 (chart h e x x), z∈(chart h e x).target :=
      (chart h e x).open_target.mem_nhds ((chart h e x).map_source (mem_chart_source E x))
    filter_upwards [hn] with z hz
    change chartAt K (h x) (h ((chart h e x).symm z))=e z
    rw [chart_symm,h.apply_symm_apply]
    apply (chartAt K (h x)).right_inv
    rwa [chart_target] at hz
  have hc : chartAt E x=chart h e x := rfl
  simpa only [hc,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id]
    using hs.contDiffWithinAt

theorem smooth_inverse (h : A ≃ₜ B) (e : E ≃L[ℝ] K) :
    letI := chartedSpace h e
    ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ h.symm := by
  letI := chartedSpace h e
  intro q
  rw [contMDiffAt_iff]
  refine ⟨h.symm.continuous.continuousAt,?_⟩
  have hs : ContDiffAt ℝ ∞ ((chart h e (h.symm q)) ∘ h.symm ∘ (chartAt K q).symm) (chartAt K q q) := by
    apply e.symm.contDiff.contDiffAt.congr_of_eventuallyEq
    have hn : ∀ᶠ z : K in 𝓝 (chartAt K q q), z∈(chartAt K q).target :=
      (chartAt K q).open_target.mem_nhds ((chartAt K q).map_source (mem_chart_source K q))
    filter_upwards [hn] with z hz
    change chart h e (h.symm q) (h.symm ((chartAt K q).symm z))=e.symm z
    rw [chart_apply,h.apply_symm_apply,h.apply_symm_apply,(chartAt K q).right_inv hz]
  have hc : chartAt E (h.symm q)=chart h e (h.symm q) := rfl
  simpa only [hc,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id]
    using hs.contDiffWithinAt

def diffeomorph (h : A ≃ₜ B) (e : E ≃L[ℝ] K) :
    letI := chartedSpace h e
    A ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,K)⟯ B := by
  letI := chartedSpace h e
  exact {h.toEquiv with contMDiff_toFun := smooth_forward h e,contMDiff_invFun := smooth_inverse h e}

#print axioms manifold
#print axioms smooth_forward
#print axioms smooth_inverse
end CannasHarness.Smooth.Ch09TransportedAtlas
