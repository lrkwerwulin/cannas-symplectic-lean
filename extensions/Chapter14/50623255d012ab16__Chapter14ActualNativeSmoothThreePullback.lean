import CannasHarness.Chapter14ActualNativeMovingTwoChart

/-! Actual pullback of smooth native three-forms, not just exterior
images. The real moving evaluations are smooth by their finite
literal coefficient expansion and the actual cross-chart derivative;
the base-change basis detects smoothness of the same intrinsic field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Filter ChartedSpace Module
open scoped Manifold ContDiff TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Evaluation
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_alt_moving_real_eval_contDiffAt (B : Basis κ ℝ F)
    (W : X → ActualAlt (Fin k) (Cx F)) (v : X → Fin k → F) (x : X)
    (hW : ∀ t : Fin k → κ, ContDiffAt ℝ ∞ (fun y =>
      cxActualAltCoeff (B.baseChange ℂ) (W y) t) x)
    (hv : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun y => v y i) x) :
    ContDiffAt ℝ ∞ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x := by
  let L (j : κ) : F →L[ℝ] ℂ := Complex.ofRealCLM.comp (B.coord j).toContinuousLinearMap
  have hL (j : κ) (i : Fin k) : ContDiffAt ℝ ∞ (fun y => L j (v y i)) x :=
    (L j).contDiff.contDiffAt.comp x (hv i)
  have hP (t : Fin k → κ) :
      ContDiffAt ℝ ∞ (fun y => ∏ i : Fin k, L (t i) (v y i)) x :=
    contDiffAt_prod (t := Finset.univ) (fun i _ => hL (t i) i)
  have h : ContDiffAt ℝ ∞
      (fun y => ∑ t : Fin k → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
        (∏ i : Fin k, L (t i) (v y i))) x :=
    ContDiffAt.sum (s := Finset.univ) (fun t _ => (hW t).mul (hP t))
  have he : (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) =
    (fun y => ∑ t : Fin k → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
      (∏ i : Fin k, L (t i) (v y i))) :=
    funext (fun y => cx_actual_alt_eval_real_lift_via_word B (W y) (v y))
  rwa [he]

end Evaluation

section Three
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ F] in
theorem cx_actual_native_three_pull_chart_eqOn_real (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (w : cxNativeAltField F N 3)
    (a : M) (b : N) (v : Fin 3 → E) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (fun z => cxActualAtlasFormInChart E M a
      (cxNativeFieldPull E M F N g w) z (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i))
      (fun z => cxActualAtlasFormInChart F N b w (G z)
        (fun i => (1 : ℂ) ⊗ₜ[ℝ] fderiv ℝ G z (v i)))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  let x := (chartAt E a).symm z
  have ha : x ∈ (chartAt E a).source := (chartAt E a).map_target hz.1
  have hb : g x ∈ (chartAt F b).source := hz.2
  have hza : chartAt E a x = z := (chartAt E a).right_inv hz.1
  have hzb : chartAt F b (g x) = G z := rfl
  have H := cx_actual_native_pullback_in_charts E M F N g hg w a x b ha hb
  rw [hza,hzb] at H
  have HE := congrArg (fun A : ActualAlt (Fin 3) (Cx E) =>
    A (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) H
  exact HE.trans (cx_alt_real_pull_tmul (fderiv ℝ G z).toLinearMap
    (cxActualAtlasFormInChart F N b w (G z)) (fun _ => 1) v)

theorem cx_actual_native_three_real_pullback_eval_smooth (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 3) (a : M) (v : Fin 3 → E) :
    ContDiffOn ℝ ∞ (fun z => cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g w.val) z
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) (chartAt E a).target := by
  intro z hz
  let b := g ((chartAt E a).symm z)
  let G := cxActualMapInCharts E M F N g a b
  let B := Basis.ofVectorSpace ℝ F
  let W (y : E) := cxActualAtlasFormInChart F N b w.val (G y)
  let V (y : E) (i : Fin 3) := fderiv ℝ G y (v i)
  have hz' : z ∈ cxActualMapChartDomain E M F N g a b := ⟨hz,mem_chart_source F b⟩
  have hG : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz').restrict_scalars ℝ
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz'
  have hc := (cx_native_atlas_coeff_regular_iff F N ∞ (B.baseChange ℂ) w.val).mp w.property b
  have hW (t : Fin 3 → Basis.ofVectorSpaceIndex ℝ F) :
      ContDiffAt ℝ ∞ (fun y => cxActualAltCoeff (B.baseChange ℂ) (W y) t) z :=
    (((contDiffOn_pi.mp hc) t).contDiffAt ((chartAt F b).open_target.mem_nhds ht)).comp z hG
  have hV (i : Fin 3) : ContDiffAt ℝ ∞ (fun y => V y i) z :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have H := cx_actual_alt_moving_real_eval_contDiffAt B W V z hW hV
  have he := (cx_actual_native_three_pull_chart_eqOn_real E M F N g hg w.val a b v).eventuallyEq_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz')
  exact (H.congr_of_eventuallyEq he).contDiffWithinAt

variable [FiniteDimensional ℝ E]

theorem cx_actual_native_smooth_three_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 3) :
    cxNativeAtlasCoeffRegular E M ∞ (cxNativeFieldPull E M F N g w.val) := by
  let B := Basis.ofVectorSpace ℝ E
  apply (cx_native_atlas_coeff_regular_iff E M ∞ (B.baseChange ℂ) _).mpr
  intro a
  apply contDiffOn_pi.mpr
  intro t
  simpa only [cx_actual_alt_coeff_apply, Basis.baseChange_apply] using
    cx_actual_native_three_real_pullback_eval_smooth E M F N g hg w a (fun i => B (t i))

def cxActualNativePullbackThree (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxNativeCoeffSections F N ∞ 3 →ₗ[ℂ] cxNativeCoeffSections E M ∞ 3 where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val, cx_actual_native_smooth_three_pullback E M F N g hg w⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

end Three

#print axioms cx_actual_alt_moving_real_eval_contDiffAt
#print axioms cx_actual_native_three_pull_chart_eqOn_real
#print axioms cx_actual_native_three_real_pullback_eval_smooth
#print axioms cx_actual_native_smooth_three_pullback
#print axioms cxActualNativePullbackThree

end CannasHarness.Chapter14ActualComplexification
