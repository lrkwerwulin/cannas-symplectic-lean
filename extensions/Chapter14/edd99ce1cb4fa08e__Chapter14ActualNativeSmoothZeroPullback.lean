import CannasHarness.Chapter14ActualCrossManifoldHolomorphicChart
import CannasHarness.Chapter14ActualNativeHolomorphicDegreeZero

/-!
# Pullback is smooth on the literal native zero-form carrier

The value is ordinary precomposition. The exact field is the already
defined native differential pullback, and the scalar derivative is the
ordinary real chain rule in the true cross-manifold overlap.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set Function ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Scalar
variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem cx_actual_native_scalar_pull_chart_eqOn (g : M → N) (f : N → ℂ)
    (a : M) (b : N) :
    EqOn (cxActualNativeScalarInChart E M a (f ∘ g))
      (cxActualNativeScalarInChart F N b f ∘ cxActualMapInCharts E M F N g a b)
      (cxActualMapChartDomain E M F N g a b) := by
  intro y hy
  change f (g ((chartAt E a).symm y)) =
    f ((chartAt F b).symm (chartAt F b (g ((chartAt E a).symm y))))
  have h : g ((chartAt E a).symm y) ∈ (chartAt F b).source := hy.2
  exact (congrArg f ((chartAt F b).left_inv h)).symm

theorem cx_actual_native_scalar_pull_chart_contDiffAt (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (f : N → ℂ) (hf : cxActualNativeScalarChartSmooth F N f) (a : M) (b : N)
    {z : E} (hz : z ∈ cxActualMapChartDomain E M F N g a b) :
    ContDiffAt ℝ ∞ (cxActualNativeScalarInChart E M a (f ∘ g)) z := by
  have hG := (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).restrict_scalars ℝ
  have ht := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hF := (hf b).contDiffAt ((chartAt F b).open_target.mem_nhds ht)
  have hcomp := hF.comp z hG
  exact hcomp.congr_of_eventuallyEq ((cx_actual_native_scalar_pull_chart_eqOn E M F N g f a b).eventuallyEq_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz))

theorem cx_actual_native_scalar_pull_smooth (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (f : N → ℂ) (hf : cxActualNativeScalarChartSmooth F N f) :
    cxActualNativeScalarChartSmooth E M (f ∘ g) := by
  intro a z hz
  let b := g ((chartAt E a).symm z)
  have hdom : z ∈ cxActualMapChartDomain E M F N g a b :=
    ⟨hz, mem_chart_source F b⟩
  exact (cx_actual_native_scalar_pull_chart_contDiffAt E M F N g hg f hf a b hdom).contDiffWithinAt

theorem cx_actual_native_scalar_pull_chart_fderiv (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (f : N → ℂ) (hf : cxActualNativeScalarChartSmooth F N f) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) :
    fderiv ℝ (cxActualNativeScalarInChart E M a (f ∘ g)) (chartAt E a x) =
      (fderiv ℝ (cxActualNativeScalarInChart F N b f) (chartAt F b (g x))).comp
        (fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x)) := by
  let z := chartAt E a x
  let G := cxActualMapInCharts E M F N g a b
  have hz := cx_actual_map_in_charts_point E M F N g a x b ha hb
  have hGR : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).restrict_scalars ℝ
  have hG : DifferentiableAt ℝ G z := hGR.differentiableAt (by simp)
  have hF := (hf b).contDiffAt ((chartAt F b).open_target.mem_nhds
    (cx_actual_map_in_charts_mapsTo E M F N g a b hz))
  have hF' : DifferentiableAt ℝ (cxActualNativeScalarInChart F N b f) (G z) :=
    hF.differentiableAt (by simp)
  have hcomp := hF'.hasFDerivAt.comp z hG.hasFDerivAt
  have heq := (cx_actual_native_scalar_pull_chart_eqOn E M F N g f a b).eventuallyEq_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz)
  calc
    _ = (fderiv ℝ (cxActualNativeScalarInChart F N b f) (G z)).comp (fderiv ℝ G z) :=
      (hcomp.congr_of_eventuallyEq heq).fderiv
    _ = _ := by
      have hv : G z = chartAt F b (g x) := cx_actual_map_in_charts_value E M F N g a x b ha
      rw [hv]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def cxActualNativePullbackZero (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeSmoothBidegree F N 0 0 →ₗ[ℂ] cxActualNativeSmoothBidegree E M 0 0 where
  toFun w := cxActualNativeSmoothScalarZeroEquiv E M
    ⟨cxActualNativeZeroValue F N w.val ∘ g, cx_actual_native_scalar_pull_smooth E M F N g hg _
      ((cx_actual_native_zero_smooth_iff F N w.val).mp w.property.1)⟩
  map_add' _ _ := Subtype.ext (cx_actual_native_zero_values_injective E M rfl)
  map_smul' _ _ := Subtype.ext (cx_actual_native_zero_values_injective E M rfl)

theorem cx_actual_native_pullback_zero_value (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0) :
    cxActualNativeZeroValue E M (cxActualNativePullbackZero E M F N g hg w).val =
      cxActualNativeZeroValue F N w.val ∘ g := rfl

theorem cx_actual_native_pullback_zero_field (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0) :
    (cxActualNativePullbackZero E M F N g hg w).val = cxNativeFieldPull E M F N g w.val := by
  apply cx_actual_native_zero_values_injective E M
  funext x
  change w.val (g x) Fin.elim0 = cxNativeFieldPull E M F N g w.val x Fin.elim0
  rw [cx_native_field_pull_eval]
  exact congrArg (w.val (g x))
    (Subsingleton.elim (α := Fin 0 → Cx (TangentSpace 𝓘(ℝ,F) (g x))) _ _)

end Scalar

#print axioms cx_actual_native_scalar_pull_chart_contDiffAt
#print axioms cx_actual_native_scalar_pull_smooth
#print axioms cx_actual_native_scalar_pull_chart_fderiv
#print axioms cxActualNativePullbackZero
#print axioms cx_actual_native_pullback_zero_field

end CannasHarness.Chapter14ActualComplexification
