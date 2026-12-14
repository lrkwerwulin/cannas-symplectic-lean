import CannasHarness.Chapter26ActualSO2MatrixCircle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The original SO(2) matrices with their inherited topology, supplied
with the ordinary circle atlas as literal smooth charts through the
matrix entry inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function
namespace CannasHarness.Smooth.Ch26Orthogonal

abbrev SO2Model := EuclideanSpace ℝ (Fin 1)
local notation "ID" => 𝓘(ℝ,SO2Model)

def so2Chart (q : ActualSO2) : OpenPartialHomeomorph ActualSO2 SO2Model :=
  actualSO2CircleHomeo.toOpenPartialHomeomorph.trans (chartAt SO2Model (actualSO2CircleHomeo q))

private theorem so2Chart_apply (p q : ActualSO2) :
    so2Chart p q = chartAt SO2Model (actualSO2CircleHomeo p) (actualSO2CircleHomeo q) := rfl

private theorem so2Chart_symm (p : ActualSO2) (x : SO2Model) :
    (so2Chart p).symm x = actualSO2CircleHomeo.symm ((chartAt SO2Model (actualSO2CircleHomeo p)).symm x) := rfl

private theorem so2Chart_source (p : ActualSO2) :
    (so2Chart p).source = actualSO2CircleHomeo ⁻¹' (chartAt SO2Model (actualSO2CircleHomeo p)).source := by
  ext q
  simp [so2Chart]

private theorem so2Chart_target (p : ActualSO2) :
    (so2Chart p).target = (chartAt SO2Model (actualSO2CircleHomeo p)).target := by
  ext q
  simp [so2Chart]

/-- The actual charted space on the original orthogonal matrix subtype. -/
@[implicit_reducible]
def actualSO2Atlas : ChartedSpace SO2Model ActualSO2 where
  atlas := range so2Chart
  chartAt := so2Chart
  mem_chart_source p := by rw [so2Chart_source]; exact mem_chart_source SO2Model (actualSO2CircleHomeo p)
  chart_mem_atlas p := mem_range_self p

attribute [local instance] actualSO2Atlas

/-- The actual matrix-entry readout and circle charts have exactly the
same genuine chart changes. -/
theorem actualSO2Manifold : IsManifold ID ∞ ActualSO2 := by
  apply isManifold_of_contDiffOn ID ∞ ActualSO2
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let c := chartAt SO2Model (actualSO2CircleHomeo p)
  let e := chartAt SO2Model (actualSO2CircleHomeo q)
  have h : ContDiffOn ℝ ∞ (fun z : SO2Model => e (c.symm z)) (c.target ∩ c.symm ⁻¹' e.source) := by
    simpa only [contDiffPregroupoid,mfld_simps,Function.comp_def] using
      ((contDiffGroupoid ∞ ID).compatible
        (chart_mem_atlas SO2Model (actualSO2CircleHomeo p))
        (chart_mem_atlas SO2Model (actualSO2CircleHomeo q))).1
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,preimage_id,range_id,inter_univ]
  change ContDiffOn ℝ ∞ (fun z : SO2Model => so2Chart q ((so2Chart p).symm z))
    ((so2Chart p).target ∩ (so2Chart p).symm ⁻¹' (so2Chart q).source)
  convert h using 1
  · funext z
    rw [so2Chart_apply,so2Chart_symm,actualSO2CircleHomeo.apply_symm_apply]
  · rw [so2Chart_target,so2Chart_source]
    ext z
    simp only [mem_inter_iff,mem_preimage,so2Chart_symm,actualSO2CircleHomeo.apply_symm_apply,c,e]

attribute [local instance] actualSO2Manifold

/-- Smoothness of the reading of the original matrix coordinates into the circle. -/
theorem actualSO2_toCircle_smooth : ContMDiff ID ID ∞ actualSO2CircleHomeo := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨actualSO2CircleHomeo.continuous.continuousAt,?_⟩
  have h : ContDiffAt ℝ ∞ ((chartAt SO2Model (actualSO2CircleHomeo p)) ∘
      actualSO2CircleHomeo ∘ (so2Chart p).symm) (so2Chart p p) := by
    apply contDiffAt_id.congr_of_eventuallyEq
    have hmem : p ∈ (so2Chart p).source := mem_chart_source SO2Model p
    filter_upwards [(so2Chart p).open_target.mem_nhds ((so2Chart p).map_source hmem)] with z hz
    change chartAt SO2Model (actualSO2CircleHomeo p) (actualSO2CircleHomeo ((so2Chart p).symm z)) = z
    rw [so2Chart_symm,actualSO2CircleHomeo.apply_symm_apply]
    exact (chartAt SO2Model (actualSO2CircleHomeo p)).right_inv (by rwa [so2Chart_target] at hz)
  have hc : chartAt SO2Model p = so2Chart p := rfl
  simpa only [hc,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id] using h.contDiffWithinAt

/-- The smooth inverse is the literal usual 2×2 rotation matrix. -/
theorem actualSO2_fromCircle_smooth : ContMDiff ID ID ∞ actualSO2CircleHomeo.symm := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨actualSO2CircleHomeo.symm.continuous.continuousAt,?_⟩
  let c := chartAt SO2Model z
  have hc : chartAt SO2Model (actualSO2CircleHomeo.symm z) = so2Chart (actualSO2CircleHomeo.symm z) := rfl
  have h : ContDiffAt ℝ ∞ (so2Chart (actualSO2CircleHomeo.symm z) ∘
      actualSO2CircleHomeo.symm ∘ c.symm) (c z) := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source SO2Model z))] with u hu
    change so2Chart (actualSO2CircleHomeo.symm z) (actualSO2CircleHomeo.symm (c.symm u)) = u
    rw [so2Chart_apply,actualSO2CircleHomeo.apply_symm_apply,actualSO2CircleHomeo.apply_symm_apply]
    exact c.right_inv hu
  simpa only [hc,extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,range_id,c] using h.contDiffWithinAt

def actualSO2CircleDiffeomorph : ActualSO2 ≃ₘ⟮ID,ID⟯ Circle where
  toEquiv := actualSO2CircleHomeo.toEquiv
  contMDiff_toFun := actualSO2_toCircle_smooth
  contMDiff_invFun := actualSO2_fromCircle_smooth

theorem actualSO2LieGroup : LieGroup ID ∞ ActualSO2 where
  contMDiff_mul := by
    have hm : ContMDiff ((ID).prod ID) ID ∞ (fun z : Circle × Circle => z.1*z.2) :=
      contMDiff_mul ID ∞
    have h := actualSO2_fromCircle_smooth.comp (hm.comp
      (actualSO2_toCircle_smooth.prodMap actualSO2_toCircle_smooth))
    convert h using 1
    funext p
    apply actualSO2CircleHomeo.injective
    exact (actualSO2_circleHomeo_mul p.1 p.2).trans
      (actualSO2CircleHomeo.apply_symm_apply _).symm
  contMDiff_inv := by
    have hinv : ContMDiff ID ID ∞ (fun z : Circle => z⁻¹) := contMDiff_id.inv
    have h := actualSO2_fromCircle_smooth.comp (hinv.comp actualSO2_toCircle_smooth)
    convert h using 1
    funext p
    apply actualSO2CircleHomeo.injective
    exact (actualSO2_circleHomeo_inv p).trans (actualSO2CircleHomeo.apply_symm_apply _).symm

theorem actualSO2Compact : CompactSpace ActualSO2 := by
  have h : IsCompact (actualSO2CircleHomeo.symm '' (Set.univ : Set Circle)) :=
    isCompact_univ.image actualSO2CircleHomeo.symm.continuous
  rw [Set.image_univ, actualSO2CircleHomeo.symm.surjective.range_eq] at h
  exact ⟨h⟩

#print axioms actualSO2Manifold
#print axioms actualSO2CircleDiffeomorph
#print axioms actualSO2LieGroup
#print axioms actualSO2Compact
end CannasHarness.Smooth.Ch26Orthogonal
