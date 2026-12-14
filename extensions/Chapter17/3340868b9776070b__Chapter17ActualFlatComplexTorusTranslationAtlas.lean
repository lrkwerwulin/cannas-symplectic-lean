import CannasHarness.Chapter17ActualFlatComplexTorusPeriodBoxes

/-! In the actual quotient charts the transition is locally an
original lattice translation of the complex ambient coordinates.
This gives the analytic complex structure and its real smooth
counterpart, with both atlases literally on the same original quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}

def flatTorusTransition (L : FlatTorusMark n) (a b : FlatTorusComplexPlane n) :
    OpenPartialHomeomorph (FlatTorusComplexPlane n) (FlatTorusComplexPlane n) :=
  (flatTorusBoxChart L a).symm.trans (flatTorusBoxChart L b)

private theorem flatTorusTransition_source_conditions
    (L : FlatTorusMark n) (a b : FlatTorusComplexPlane n) {z : FlatTorusComplexPlane n}
    (hz : z ∈ (flatTorusTransition L a b).source) :
    z ∈ flatTorusBox L a ∧ flatTorusProjection L z ∈ (flatTorusBoxChart L b).source := by
  simpa only [flatTorusTransition,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff,Set.mem_preimage,flatTorusBoxChart_target,flatTorusBoxChart_inverse_literal] using hz

theorem flatTorusTransition_locally_literal_lattice_translation
    (L : FlatTorusMark n) (a b z : FlatTorusComplexPlane n)
    (hz : z ∈ (flatTorusTransition L a b).source) :
    ∃ v ∈ flatTorusLattice L, ∃ U : Set (FlatTorusComplexPlane n), IsOpen U ∧ z ∈ U ∧
      U ⊆ (flatTorusTransition L a b).source ∧
      EqOn (flatTorusTransition L a b) (fun w => w+v) U := by
  obtain ⟨_,hy⟩ := flatTorusTransition_source_conditions L a b hz
  let C := flatTorusBoxChart L b
  let y := C (flatTorusProjection L z)
  have hy' : y ∈ flatTorusBox L b := C.map_source hy
  let v := y-z
  have hπ : flatTorusProjection L y = flatTorusProjection L z := C.left_inv hy
  have hv : v ∈ flatTorusLattice L := (flatTorusProjection_eq_iff L y z).1 hπ
  let U := (flatTorusTransition L a b).source ∩ (fun w => w+v) ⁻¹' flatTorusBox L b
  have ho : IsOpen U := (flatTorusTransition L a b).open_source.inter
    ((flatTorusBox_open L b).preimage (continuous_id.add continuous_const))
  have hzy : z+v=y := by show z+(y-z)=y; abel
  refine ⟨v,hv,U,ho,⟨hz,?_⟩,inter_subset_left,?_⟩
  · change z+v ∈ flatTorusBox L b
    rwa [hzy]
  · intro x hx
    change C (flatTorusProjection L x) = x+v
    rw [← flatTorusProjection_period L x v hv]
    exact flatTorusBoxChart_projection L b (x+v) hx.2

theorem flatTorusTransition_contDiffOn (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 (FlatTorusComplexPlane n)] (r : ℕ∞ω)
    (L : FlatTorusMark n) (a b : FlatTorusComplexPlane n) :
    ContDiffOn 𝕜 r (flatTorusTransition L a b) (flatTorusTransition L a b).source := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  obtain ⟨v,_,U,hU,hzU,_,he⟩ := flatTorusTransition_locally_literal_lattice_translation L a b z hz
  have h : ContDiff 𝕜 r (fun w : FlatTorusComplexPlane n => w+v) := contDiff_id.add contDiff_const
  exact ⟨U,hU,hzU,h.contDiffOn.congr (fun _ hw => he hw.2)⟩

private def flatTorusChosenRepresentative (L : FlatTorusMark n) (q : ActualFlatComplexTorus L) :
    FlatTorusComplexPlane n :=
  Classical.choose ((flatTorusProjection_open_quotient L).surjective q)

private theorem flatTorusChosenRepresentative_projection (L : FlatTorusMark n)
    (q : ActualFlatComplexTorus L) :
    flatTorusProjection L (flatTorusChosenRepresentative L q) = q :=
  Classical.choose_spec ((flatTorusProjection_open_quotient L).surjective q)

instance flatTorusActualChartedSpace (L : FlatTorusMark n) :
    ChartedSpace (FlatTorusComplexPlane n) (ActualFlatComplexTorus L) where
  atlas := Set.range (flatTorusBoxChart L)
  chartAt q := flatTorusBoxChart L (flatTorusChosenRepresentative L q)
  mem_chart_source q := by
    rw [flatTorusBoxChart_source]
    exact ⟨_,flatTorus_mem_own_box L _,flatTorusChosenRepresentative_projection L q⟩
  chart_mem_atlas q := ⟨flatTorusChosenRepresentative L q,rfl⟩

instance flatTorusActualComplexManifold (L : FlatTorusMark n) :
    IsManifold (𝓘(ℂ,FlatTorusComplexPlane n)) ω (ActualFlatComplexTorus L) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,flatTorusTransition] using
    flatTorusTransition_contDiffOn ℂ ω L a b

instance flatTorusActualRealManifold (L : FlatTorusMark n) :
    IsManifold (𝓘(ℝ,FlatTorusComplexPlane n)) ∞ (ActualFlatComplexTorus L) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.preimage_id_eq,Set.range_id,Set.inter_univ,id_eq,flatTorusTransition] using
    flatTorusTransition_contDiffOn ℝ ∞ L a b

#print axioms flatTorusTransition_locally_literal_lattice_translation
#print axioms flatTorusTransition_contDiffOn
#print axioms flatTorusActualComplexManifold
#print axioms flatTorusActualRealManifold

end CannasHarness.Ch17ActualFlatComplexTorus
