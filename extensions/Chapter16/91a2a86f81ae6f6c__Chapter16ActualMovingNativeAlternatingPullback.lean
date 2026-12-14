import CannasHarness.Chapter14ActualAltMovingTupleDerivative
import CannasHarness.Chapter14ActualNativeBarScalarPullback

/-!
# Smooth moving evaluation on every finite tuple of actual real tensor slots

Every real slot moves by the true real derivative of the actual
cross-chart map. The smoothness criterion reads the literal native
coefficient table, not a substituted tensor.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1180000
noncomputable section

open Set Function ChartedSpace Module
open scoped Manifold ContDiff TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Evaluation
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_finite_moving_real_eval_contDiffAt (B : Basis κ ℝ F)
    (W : X → ActualAlt (Fin k) (Cx F)) (v : X → Fin k → F) (x : X)
    (hW : ∀ t : Fin k → κ, ContDiffAt ℝ ∞ (fun y => cxActualAltCoeff (B.baseChange ℂ) (W y) t) x)
    (hv : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun y => v y i) x) :
    ContDiffAt ℝ ∞ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x := by
  let L (j : κ) : F →L[ℝ] ℂ := Complex.ofRealCLM.comp (B.coord j).toContinuousLinearMap
  have hL (j : κ) (i : Fin k) : ContDiffAt ℝ ∞ (fun y => L j (v y i)) x :=
    (L j).contDiff.contDiffAt.comp x (hv i)
  have h : ContDiffAt ℝ ∞
      (fun y => ∑ t : Fin k → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
        (∏ i, L (t i) (v y i))) x :=
    ContDiffAt.sum (s := Finset.univ) (fun t _ => (hW t).mul
      (contDiffAt_prod (t := Finset.univ) (fun i _ => hL (t i) i)))
  have he : (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) =
    (fun y => ∑ t : Fin k → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
      (∏ i, L (t i) (v y i))) := by
    funext y
    change W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i) =
      ∑ t : Fin k → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
        ∏ i, (B.coord (t i) (v y i) : ℂ)
    exact cx_actual_alt_eval_real_lift_via_word B (W y) (v y)
  rwa [he]

end Evaluation

section Chart
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

theorem cx_actual_native_finite_pull_chart_eqOn_real {k : ℕ} (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeAltField F N k)
    (a : M) (b : N) (v : Fin k → E) :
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
  have HE := congrArg (fun A : ActualAlt (Fin k) (Cx E) =>
    A (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) H
  exact HE.trans (cx_alt_real_pull_tmul (fderiv ℝ G z).toLinearMap
    (cxActualAtlasFormInChart F N b w (G z)) (fun _ => 1) v)

end Chart

#print axioms cx_actual_finite_moving_real_eval_contDiffAt
#print axioms cx_actual_native_finite_pull_chart_eqOn_real

end CannasHarness.Chapter14ActualComplexification
