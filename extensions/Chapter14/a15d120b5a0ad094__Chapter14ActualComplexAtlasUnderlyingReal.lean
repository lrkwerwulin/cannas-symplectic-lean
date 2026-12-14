import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# One genuine complex atlas, restricted to its underlying real atlas

The common ChartedSpace is unchanged. Actual complex smoothness of its
open overlap maps restricts scalars, and both extended charts have
exactly the same functions as the underlying chosen open charts.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Atlas
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

theorem cx_same_complex_atlas_real (n : ℕ∞ω) [IsManifold IC n M] : IsManifold IR n M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have hC := ((contDiffGroupoid n IC).compatible he he').1
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
    hC.restrict_scalars ℝ

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_real_extended_chart_function (a : M) :
    (extChartAt IR a : M → E) = (chartAt E a : M → E) := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_real_extended_chart_inverse_function (a : M) :
    ((extChartAt IR a).symm : E → M) = ((chartAt E a).symm : E → M) := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_complex_extended_chart_function (a : M) :
    (extChartAt IC a : M → E) = (chartAt E a : M → E) := by
  simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_complex_extended_chart_inverse_function (a : M) :
    ((extChartAt IC a).symm : E → M) = ((chartAt E a).symm : E → M) := by
  simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]

def cxActualAtlasOverlap (a b : M) : OpenPartialHomeomorph E E :=
  (chartAt E a).symm.trans (chartAt E b)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_atlas_overlap_real_formula (a b : M) :
    (cxActualAtlasOverlap E M a b : E → E) =
      (extChartAt IR b : M → E) ∘ ((extChartAt IR a).symm : E → M) := by
  rw [cx_real_extended_chart_function, cx_real_extended_chart_inverse_function]
  rfl

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_atlas_overlap_complex_formula (a b : M) :
    (cxActualAtlasOverlap E M a b : E → E) =
      (extChartAt IC b : M → E) ∘ ((extChartAt IC a).symm : E → M) := by
  rw [cx_complex_extended_chart_function, cx_complex_extended_chart_inverse_function]
  rfl

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_atlas_overlap_point (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    chartAt E a x ∈ (cxActualAtlasOverlap E M a b).source := by
  change chartAt E a x ∈ (chartAt E a).target ∧
    (chartAt E a).symm (chartAt E a x) ∈ (chartAt E b).source
  refine ⟨(chartAt E a).map_source ha, ?_⟩
  rw [(chartAt E a).left_inv ha]
  exact hb

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_complex_smooth_on (n : ℕ∞ω) [IsManifold IC n M] (a b : M) :
    ContDiffOn ℂ n (cxActualAtlasOverlap E M a b) (cxActualAtlasOverlap E M a b).source := by
  have h := ((contDiffGroupoid n IC).compatible (chart_mem_atlas E a) (chart_mem_atlas E b)).1
  change ContDiffOn ℂ n
    ((IC : E → E) ∘ (cxActualAtlasOverlap E M a b : E → E) ∘ ((IC).symm : E → E))
    (((IC).symm : E → E) ⁻¹' (cxActualAtlasOverlap E M a b).source ∩ Set.range (IC : E → E)) at h
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ] using h

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_differentiable {a b x : M} [IsManifold IC 1 M]
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    DifferentiableAt ℂ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x) :=
  ((cx_actual_overlap_complex_smooth_on E M 1 a b).contDiffAt
    ((cxActualAtlasOverlap E M a b).open_source.mem_nhds
      (cx_actual_atlas_overlap_point E M a b x ha hb))).differentiableAt (by simp)

end Atlas

#print axioms cx_same_complex_atlas_real
#print axioms cx_real_extended_chart_function
#print axioms cx_real_extended_chart_inverse_function
#print axioms cx_complex_extended_chart_function
#print axioms cx_complex_extended_chart_inverse_function
#print axioms cxActualAtlasOverlap
#print axioms cx_actual_atlas_overlap_real_formula
#print axioms cx_actual_atlas_overlap_complex_formula
#print axioms cx_actual_atlas_overlap_point
#print axioms cx_actual_overlap_complex_smooth_on
#print axioms cx_actual_overlap_differentiable

end CannasHarness.Chapter14ActualComplexification
