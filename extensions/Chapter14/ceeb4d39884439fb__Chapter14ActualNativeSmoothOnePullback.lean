import CannasHarness.Chapter14ActualNativeRealOneChart
import CannasHarness.Chapter14ActualNativeBarScalarPullback

/-!
# Smooth pullback of the actual native one-form

The moving tangent slot uses the true derivative of the cross-chart
map, and its evaluation is smooth on the exact open preimage. The
actual native smooth section is the literal differential pullback field.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Function ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section One
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

variable {ν : Type*} [Fintype ν]

omit [FiniteDimensional ℝ E] in
theorem cx_actual_native_one_pull_chart_eqOn_real (B : Basis ν ℝ F)
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxNativeAltField F N 1)
    (a : M) (b : N) (v : E) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => cxActualNativeOneValue E
      (cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g w) z) (realLift E v))
      (fun z => cxActualRealLiftOneChart F N B b w (G z) (fderiv ℝ G z v))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  let x := (chartAt E a).symm z
  have ha : x ∈ (chartAt E a).source := (chartAt E a).map_target hz.1
  have hb : g x ∈ (chartAt F b).source := hz.2
  have hza : chartAt E a x = z := (chartAt E a).right_inv hz.1
  have hzb : chartAt F b (g x) = G z := rfl
  have H := cx_actual_native_pullback_one_eval_in_charts E M F N g hg w a x b ha hb v
  rw [hza, hzb] at H
  exact H.trans (cx_actual_real_lift_one_chart_eval F N B b w (G z) (fderiv ℝ G z v)).symm

omit [FiniteDimensional ℝ E] in
theorem cx_actual_native_smooth_one_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 1) :
    cxNativeAtlasCoeffRegular E M ∞ (cxNativeFieldPull E M F N g w.val) := by
  apply cx_actual_native_one_coeff_smooth_of_real_eval
  intro a v z hz
  let b := g ((chartAt E a).symm z)
  let G := cxActualMapInCharts E M F N g a b
  let B := Basis.ofVectorSpace ℝ F
  have hz' : z ∈ cxActualMapChartDomain E M F N g a b := ⟨hz,mem_chart_source F b⟩
  have hG : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz').restrict_scalars ℝ
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz'
  have hW := (cx_actual_real_lift_one_chart_norm_smooth F N B b w.val w.property).contDiffAt
    ((chartAt F b).open_target.mem_nhds ht)
  have hL : ContDiffAt ℝ ∞ (fun q : E => fderiv ℝ G q v) z :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hC := (hW.comp z hG).clm_apply hL
  have H := cx_actual_native_one_pull_chart_eqOn_real E M F N B g hg w.val a b v
  exact (hC.congr_of_eventuallyEq <| H.eventuallyEq_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz')).contDiffWithinAt

def cxActualNativePullbackOne (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxNativeCoeffSections F N ∞ 1 →ₗ[ℂ] cxNativeCoeffSections E M ∞ 1 where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val, cx_actual_native_smooth_one_pullback E M F N g hg w⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

omit [FiniteDimensional ℝ E] in
theorem cx_actual_native_pullback_one_field (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 1) :
    (cxActualNativePullbackOne E M F N g hg w).val = cxNativeFieldPull E M F N g w.val := rfl

end One

#print axioms cx_actual_native_one_pull_chart_eqOn_real
#print axioms cx_actual_native_smooth_one_pullback
#print axioms cxActualNativePullbackOne
#print axioms cx_actual_native_pullback_one_field

end CannasHarness.Chapter14ActualComplexification
