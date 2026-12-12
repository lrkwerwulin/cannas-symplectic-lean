import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Native atlas pulled back by an ACTUAL homeomorphism, keeping the
source topology unchanged. Both smooth directions are constructed
from actual chart expressions; no diffeomorphism witness is input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29NativeHomeomorphicAtlas
variable {H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y] (F : X≃ₜY)

/-- Actual atlas on the PRE-EXISTING source topology. -/
@[reducible]
def nativeHomeomorphicChartedSpace : ChartedSpace H X where
  atlas := (fun c : OpenPartialHomeomorph Y H↦F.toOpenPartialHomeomorph.trans c) '' atlas H Y
  chartAt x := F.toOpenPartialHomeomorph.trans (chartAt H (F x))
  mem_chart_source x := ⟨mem_univ x,mem_chart_source H (F x)⟩
  chart_mem_atlas x := ⟨chartAt H (F x),chart_mem_atlas H (F x),rfl⟩

omit [NormedSpace ℝ H] in
theorem nativeHomeomorphicChartAt_value (x y : X) :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    chartAt H x y=chartAt H (F x) (F y) := rfl

omit [NormedSpace ℝ H] in
theorem nativeHomeomorphicChartAt_inverse (x : X) (y : H) :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    (chartAt H x).symm y=F.symm ((chartAt H (F x)).symm y) := rfl

omit [NormedSpace ℝ H] [ChartedSpace H Y] in
/-- Actual chart transitions cancel the actual two-sided homeomorphism
exactly, including source and inverse, not only an informal formula. -/
theorem nativeHomeomorphic_transition (c d : OpenPartialHomeomorph Y H) :
    (F.toOpenPartialHomeomorph.trans c).symm.trans (F.toOpenPartialHomeomorph.trans d)=c.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro y
    change d (F (F.symm (c.symm y)))=d (c.symm y)
    rw [F.apply_symm_apply]
  · intro y
    change c (F (F.symm (d.symm y)))=c (d.symm y)
    rw [F.apply_symm_apply]
  · ext y
    simp

/-- Genuine native IsManifold for that exact pulled-back atlas. -/
theorem nativeHomeomorphicIsManifold [IsManifold 𝓘(ℝ,H) ∞ Y] :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    IsManifold 𝓘(ℝ,H) ∞ X := by
  letI := nativeHomeomorphicChartedSpace (H := H) F
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
  have h := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,H)) (n := ∞) hc)
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,H)) (n := ∞) hd)
  simpa only [nativeHomeomorphic_transition,contDiffPregroupoid,mfld_simps] using h.1

/-- Native forward smoothness from the exact chart expression, rather
than assuming the topological comparison to be smooth. -/
theorem nativeHomeomorphic_forward_contMDiff :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ F := by
  letI := nativeHomeomorphicChartedSpace (H := H) F
  intro x
  rw [contMDiffAt_iff]
  refine ⟨F.continuous.continuousAt,?_⟩
  have hEq : writtenInExtChartAt 𝓘(ℝ,H) 𝓘(ℝ,H) x F=ᶠ[𝓝 (extChartAt 𝓘(ℝ,H) x x)] (fun y : H↦y) := by
    filter_upwards [chart_target_mem_nhds H (F x)] with y hy
    change (chartAt H (F x)) (F (F.symm ((chartAt H (F x)).symm y)))=y
    rw [F.apply_symm_apply]
    exact (chartAt H (F x)).right_inv hy
  have h := (contDiffAt_id (𝕜 := ℝ) (E := H) (n := ∞)).congr_of_eventuallyEq hEq
  simpa only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id] using h.contDiffWithinAt (s := univ)

/-- Native inverse smoothness, again from actual chart expressions. -/
theorem nativeHomeomorphic_inverse_contMDiff :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ F.symm := by
  letI := nativeHomeomorphicChartedSpace (H := H) F
  intro y
  rw [contMDiffAt_iff]
  refine ⟨F.symm.continuous.continuousAt,?_⟩
  have hEq : writtenInExtChartAt 𝓘(ℝ,H) 𝓘(ℝ,H) y F.symm=ᶠ[𝓝 (extChartAt 𝓘(ℝ,H) y y)] (fun z : H↦z) := by
    filter_upwards [chart_target_mem_nhds H y] with z hz
    change (chartAt H (F (F.symm y))) (F (F.symm ((chartAt H y).symm z)))=z
    rw [F.apply_symm_apply,F.apply_symm_apply]
    exact (chartAt H y).right_inv hz
  have h := (contDiffAt_id (𝕜 := ℝ) (E := H) (n := ∞)).congr_of_eventuallyEq hEq
  simpa only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id] using h.contDiffWithinAt (s := univ)

/-- The actual initial homeomorphism becomes an actual native
Diffeomorph for its proved inherited-topology atlas. -/
def nativeHomeomorphicDiffeomorph :
    letI := nativeHomeomorphicChartedSpace (H := H) F
    X≃ₘ⟮𝓘(ℝ,H),𝓘(ℝ,H)⟯Y := by
  letI := nativeHomeomorphicChartedSpace (H := H) F
  exact { F.toEquiv with
    contMDiff_toFun := nativeHomeomorphic_forward_contMDiff (H := H) F
    contMDiff_invFun := nativeHomeomorphic_inverse_contMDiff (H := H) F }

end CannasHarness.Chapter29NativeHomeomorphicAtlas
