import CannasHarness.Chapter09NoncompactTubeBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeAtlasTransport
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E Y]
local notation "IE" => 𝓘(ℝ,E)

def chart (e : X≃ₜY) (p : X) : OpenPartialHomeomorph X E :=
  e.toOpenPartialHomeomorph.trans (chartAt E (e p))

omit [NormedSpace ℝ E] in
theorem chart_source (e : X≃ₜY) (p x : X) :
    x∈(chart (E := E) e p).source ↔ e x∈(chartAt E (e p)).source := by
  change (x∈(univ : Set X) ∧ e x∈(chartAt E (e p)).source) ↔ _
  exact ⟨And.right,fun h=>⟨mem_univ x,h⟩⟩

omit [NormedSpace ℝ E] in
theorem chart_target (e : X≃ₜY) (p : X) :
    (chart (E := E) e p).target=(chartAt E (e p)).target := by
  change (chartAt E (e p)).target∩(chartAt E (e p)).symm ⁻¹' (univ : Set Y)=_
  rw [preimage_univ,inter_univ]

@[implicit_reducible]
def nativeAtlas (e : X≃ₜY) : ChartedSpace E X where
  atlas := range (chart (E := E) e)
  chartAt x := chart (E := E) e x
  mem_chart_source x := (chart_source (E := E) e x x).mpr (mem_chart_source E (e x))
  chart_mem_atlas x := mem_range_self x

variable [IsManifold 𝓘(ℝ,E) ∞ Y]

/-- Smooth atlas pulled back by an ACTUAL proved homeomorphism while
preserving the already fixed topology. Its transition smoothness is
proved, not included in the homeomorphism hypotheses. -/
theorem native_manifold (e : X≃ₜY) :
    letI := nativeAtlas (E := E) e
    IsManifold IE ∞ X := by
  letI := nativeAtlas (E := E) e
  apply isManifold_of_contDiffOn IE ∞ X
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,preimage_id,range_id,inter_univ]
  intro y hy
  have hp : y∈(chartAt E (e p)).target := (chart_target (E := E) e p) ▸ hy.1
  have hq : (chartAt E (e p)).symm y∈(chartAt E (e q)).source := by
    have hh := (chart_source (E := E) e q ((chart (E := E) e p).symm y)).mp hy.2
    change e (e.symm ((chartAt E (e p)).symm y))∈(chartAt E (e q)).source at hh
    simpa only [e.apply_symm_apply] using hh
  have hInv := contMDiffAt_symm_of_mem_maximalAtlas (I := IE) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (e p)) hp
  have hExt := contMDiffAt_of_mem_maximalAtlas (I := IE) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas (e q)) hq
  have hh : ContDiffWithinAt ℝ ∞ ((chartAt E (e q)) ∘ (chartAt E (e p)).symm)
      ((chart (E := E) e p).symm.trans (chart (E := E) e q)).source y :=
    (hExt.comp y hInv).contDiffAt.contDiffWithinAt
  convert hh using 1
  funext z
  change (chartAt E (e q)) (e (e.symm ((chartAt E (e p)).symm z)))=
    (chartAt E (e q)) ((chartAt E (e p)).symm z)
  rw [e.apply_symm_apply]

theorem homeo_smooth (e : X≃ₜY) :
    letI := nativeAtlas (E := E) e
    ContMDiff IE IE ∞ e := by
  letI := nativeAtlas (E := E) e
  intro x
  apply contMDiffAt_iff_source.mpr
  simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id,contMDiffWithinAt_univ]
  have heq : e ∘ (chart (E := E) e x).symm=(chartAt E (e x)).symm := by
    funext y
    exact e.apply_symm_apply _
  rw [show (chartAt E x) = chart (E := E) e x from rfl,heq]
  exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (e x))
    (mem_chart_target E (e x))

theorem homeo_symm_smooth (e : X≃ₜY) :
    letI := nativeAtlas (E := E) e
    ContMDiff IE IE ∞ e.symm := by
  letI := nativeAtlas (E := E) e
  intro y
  apply contMDiffAt_iff_target.mpr
  refine ⟨e.symm.continuous.continuousAt,?_⟩
  simp only [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
  have heq : (chart (E := E) e (e.symm y)) ∘ e.symm=chartAt E y := by
    funext z
    change (chartAt E (e (e.symm y))) (e (e.symm z))=(chartAt E y) z
    rw [e.apply_symm_apply,e.apply_symm_apply]
  rw [show (chartAt E (e.symm y)) = chart (E := E) e (e.symm y) from rfl,heq]
  exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (mem_chart_source E y)

def nativeDiffeomorph (e : X≃ₜY) :
    letI := nativeAtlas (E := E) e
    X≃ₘ⟮IE,IE⟯Y := by
  letI := nativeAtlas (E := E) e
  exact { e.toEquiv with contMDiff_toFun := homeo_smooth e,contMDiff_invFun := homeo_symm_smooth e }

#print axioms chart_source
#print axioms chart_target
#print axioms native_manifold
#print axioms homeo_smooth
#print axioms homeo_symm_smooth
#print axioms nativeDiffeomorph
end CannasHarness.Smooth.Ch09NativeAtlasTransport
