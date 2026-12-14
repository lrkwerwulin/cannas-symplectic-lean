import CannasHarness.Chapter16ActualMovingNativeAlternatingPullback

/-!
# Actual smooth holomorphic pullback on arbitrary finite-degree native forms

Smoothness of the moving entries in the true cross-chart domain
gives smoothness of every fixed real lift evaluation. The exact
complex base-change basis detects the original coefficient regularity
of the literal mfderiv pullback, giving a complex-linear map.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1220000
noncomputable section

open Set Function Filter ChartedSpace Module
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Smooth
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

variable {k : ℕ}

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

theorem cx_actual_native_finite_real_pullback_eval_smooth (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ k) (a : M) (v : Fin k → E) :
    ContDiffOn ℝ ∞ (fun z => cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g w.val) z
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) (chartAt E a).target := by
  intro z hz
  let b := g ((chartAt E a).symm z)
  let G := cxActualMapInCharts E M F N g a b
  let B := Basis.ofVectorSpace ℝ F
  let W (y : E) := cxActualAtlasFormInChart F N b w.val (G y)
  let V (y : E) (i : Fin k) := fderiv ℝ G y (v i)
  have hz' : z ∈ cxActualMapChartDomain E M F N g a b := ⟨hz,mem_chart_source F b⟩
  have hG : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz').restrict_scalars ℝ
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz'
  have hc := (cx_native_atlas_coeff_regular_iff F N ∞ (B.baseChange ℂ) w.val).mp w.property b
  have hW (t : Fin k → Basis.ofVectorSpaceIndex ℝ F) :
      ContDiffAt ℝ ∞ (fun y => cxActualAltCoeff (B.baseChange ℂ) (W y) t) z :=
    (((contDiffOn_pi.mp hc) t).contDiffAt ((chartAt F b).open_target.mem_nhds ht)).comp z hG
  have hV (i : Fin k) : ContDiffAt ℝ ∞ (fun y => V y i) z :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have H := cx_actual_finite_moving_real_eval_contDiffAt B W V z hW hV
  have he := (cx_actual_native_finite_pull_chart_eqOn_real E M F N g hg w.val a b v).eventuallyEq_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz')
  exact (H.congr_of_eventuallyEq he).contDiffWithinAt

variable [FiniteDimensional ℝ E]

theorem cx_actual_native_smooth_finite_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ k) :
    cxNativeAtlasCoeffRegular E M ∞ (cxNativeFieldPull E M F N g w.val) := by
  let B := Basis.ofVectorSpace ℝ E
  apply (cx_native_atlas_coeff_regular_iff E M ∞ (B.baseChange ℂ) _).mpr
  intro a
  apply contDiffOn_pi.mpr
  intro t
  simpa only [cx_actual_alt_coeff_apply, Basis.baseChange_apply] using
    cx_actual_native_finite_real_pullback_eval_smooth E M F N g hg w a (fun i => B (t i))

def cxActualNativePullbackSmooth (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxNativeCoeffSections F N ∞ k →ₗ[ℂ] cxNativeCoeffSections E M ∞ k where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val, cx_actual_native_smooth_finite_pullback E M F N g hg w⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

theorem cx_actual_native_pullback_smooth_field (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ k) :
    (cxActualNativePullbackSmooth E M F N g hg w).val = cxNativeFieldPull E M F N g w.val := rfl

end Smooth

#print axioms cx_actual_native_finite_real_pullback_eval_smooth
#print axioms cx_actual_native_smooth_finite_pullback
#print axioms cxActualNativePullbackSmooth
#print axioms cx_actual_native_pullback_smooth_field

end CannasHarness.Chapter14ActualComplexification
