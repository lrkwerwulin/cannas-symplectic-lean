import CannasHarness.Chapter14ActualComplexAtlasDerivativeOverlap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The real derivative of a genuine holomorphic map in two actual charts

The spaces and chart models may be different. The domain enforces that
both chart operations are valid; the complex derivative restricts to the
ordinary real manifold derivative conjugated by those genuine charts.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set Function ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Chart
variable (E M F N : Type*) [TopologicalSpace E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace F] [TopologicalSpace N] [ChartedSpace F N]

def cxActualMapChartDomain (g : M → N) (a : M) (b : N) : Set E :=
  (chartAt E a).target ∩ (g ∘ ((chartAt E a).symm : E → M)) ⁻¹' (chartAt F b).source

def cxActualMapInCharts (g : M → N) (a : M) (b : N) : E → F :=
  (chartAt F b : N → F) ∘ (g ∘ ((chartAt E a).symm : E → M))

theorem cx_actual_map_chart_domain_open (g : M → N) (hg : Continuous g) (a : M) (b : N) :
    IsOpen (cxActualMapChartDomain E M F N g a b) :=
  (hg.comp_continuousOn (chartAt E a).continuousOn_symm).isOpen_inter_preimage
    (chartAt E a).open_target (chartAt F b).open_source

theorem cx_actual_map_in_charts_mapsTo (g : M → N) (a : M) (b : N) :
    MapsTo (cxActualMapInCharts E M F N g a b) (cxActualMapChartDomain E M F N g a b)
      (chartAt F b).target :=
  fun _ hz => (chartAt F b).map_source hz.2

theorem cx_actual_map_in_charts_point (g : M → N) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) :
    chartAt E a x ∈ cxActualMapChartDomain E M F N g a b := by
  refine ⟨(chartAt E a).map_source ha, ?_⟩
  change g ((chartAt E a).symm (chartAt E a x)) ∈ (chartAt F b).source
  rw [(chartAt E a).left_inv ha]
  exact hb

theorem cx_actual_map_in_charts_value (g : M → N) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) :
    cxActualMapInCharts E M F N g a b (chartAt E a x) = chartAt F b (g x) := by
  change chartAt F b (g ((chartAt E a).symm (chartAt E a x))) = _
  rw [(chartAt E a).left_inv ha]

end Chart

section Derivative
variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_holomorphic_map_in_charts_contDiffAt (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (a : M) (b : N) {z : E}
    (hz : z ∈ cxActualMapChartDomain E M F N g a b) :
    ContDiffAt ℂ ∞ (cxActualMapInCharts E M F N g a b) z := by
  have hA : ContMDiffAt IC IC ∞ ((chartAt E a).symm : E → M) z :=
    (contMDiffOn_chart_symm (I := IC) (x := a) z hz.1).contMDiffAt
      ((chartAt E a).open_target.mem_nhds hz.1)
  have hB : ContMDiffAt JC JC ∞ (chartAt F b : N → F) (g ((chartAt E a).symm z)) :=
    (contMDiffOn_chart (I := JC) (x := b) _ hz.2).contMDiffAt
      ((chartAt F b).open_source.mem_nhds hz.2)
  exact (hB.comp z ((hg _).comp z hA)).contDiffAt

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

theorem cx_actual_holomorphic_map_real_mdifferentiable (g : M → N)
    (hg : ContMDiff IC JC ∞ g) : MDifferentiable IR JR g := by
  intro x
  refine (mdifferentiableAt_iff g x).mpr ⟨hg.continuous.continuousAt, ?_⟩
  have hh := cx_actual_map_in_charts_point E M F N g x x (g x)
    (mem_chart_source E x) (mem_chart_source F (g x))
  have h := cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg x (g x) hh
  have hd := (h.restrict_scalars ℝ).differentiableAt (by simp)
  simpa only [writtenInExtChartAt, cx_real_extended_chart_function,
    cx_real_extended_chart_inverse_function, modelWithCornersSelf_coe, Set.range_id,
    differentiableWithinAt_univ, cxActualMapInCharts, Function.comp_assoc] using hd

set_option backward.isDefEq.respectTransparency false in
theorem cx_actual_holomorphic_map_chart_real_deriv (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) :
    fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x) =
      (cxRealChartD F N b (g x)).comp
        ((mfderiv IR JR g x).comp (cxRealChartDInv E M a x)) := by
  letI : IsManifold IR 1 M := cx_same_complex_atlas_real E M 1
  letI : IsManifold JR 1 N := cx_same_complex_atlas_real F N 1
  let e := extChartAt IR a
  let e' := extChartAt JR b
  have he : x ∈ e.source := by simpa only [e, extChartAt_source] using ha
  have hrev := e.left_inv he
  have hEu : Set.range (IR : E → E) = Set.univ := by
    rw [modelWithCornersSelf_coe, Set.range_id]
  have hA := mdifferentiableWithinAt_extChartAt_symm (I := IR) (x := a) (e.map_source he)
  rw [hEu, mdifferentiableWithinAt_univ] at hA
  have hG : MDifferentiableAt IR JR g (e.symm (e x)) := by
    rw [hrev]
    exact cx_actual_holomorphic_map_real_mdifferentiable E M F N g hg x
  have hB : MDifferentiableAt JR JR (e' : N → F) (g (e.symm (e x))) := by
    rw [hrev]
    exact mdifferentiableAt_extChartAt hb
  have h1 := mfderiv_comp (e x) hB (hG.comp (e x) hA)
  have h2 := mfderiv_comp (e x) hG hA
  rw [h2, mfderiv_eq_fderiv] at h1
  have hval : e x = chartAt E a x := congrFun (cx_real_extended_chart_function E M a) x
  have hh : (e' : N → F) ∘ (g ∘ (e.symm : E → M)) = cxActualMapInCharts E M F N g a b := by
    dsimp only [e,e',cxActualMapInCharts]
    rw [cx_real_extended_chart_function, cx_real_extended_chart_inverse_function]
  change fderiv ℝ ((e' : N → F) ∘ (g ∘ (e.symm : E → M))) (e x) =
    (mfderiv JR JR e' (g (e.symm (e x)))).comp
      ((mfderiv IR JR g (e.symm (e x))).comp (mfderiv IR IR e.symm (e x))) at h1
  rw [hh, hrev] at h1
  simpa only [cxRealChartD, cxRealChartDInv, hEu, mfderivWithin_univ,
    ← hval, e, e'] using h1

theorem cx_actual_holomorphic_map_chart_real_commutes_I (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (a : M) (b : N) {z : E}
    (hz : z ∈ cxActualMapChartDomain E M F N g a b) (v : E) :
    fderiv ℝ (cxActualMapInCharts E M F N g a b) z (Complex.I • v) =
      Complex.I • fderiv ℝ (cxActualMapInCharts E M F N g a b) z v := by
  have hd := (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).differentiableAt
    (by simp)
  rw [hd.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ (cxActualMapInCharts E M F N g a b) z) Complex.I v

end Derivative

#print axioms cx_actual_map_chart_domain_open
#print axioms cx_actual_holomorphic_map_in_charts_contDiffAt
#print axioms cx_actual_holomorphic_map_real_mdifferentiable
#print axioms cx_actual_holomorphic_map_chart_real_deriv
#print axioms cx_actual_holomorphic_map_chart_real_commutes_I

end CannasHarness.Chapter14ActualComplexification
