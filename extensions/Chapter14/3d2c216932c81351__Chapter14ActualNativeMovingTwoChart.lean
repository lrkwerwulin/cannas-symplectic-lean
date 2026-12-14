import CannasHarness.Chapter14ActualAltMovingTupleDerivative
import CannasHarness.Chapter14ActualNativeBarScalarPullback

/-!
# Genuine smooth moving evaluation on two actual real tensor slots

The two real slots move by the true real derivative of the actual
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
variable {κ : Type*} [Fintype κ]

theorem cx_actual_two_moving_real_eval_contDiffAt (B : Basis κ ℝ F)
    (W : X → ActualAlt (Fin 2) (Cx F)) (v : X → Fin 2 → F) (x : X)
    (hW : ∀ t : Fin 2 → κ, ContDiffAt ℝ ∞ (fun y => cxActualAltCoeff (B.baseChange ℂ) (W y) t) x)
    (hv : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun y => v y i) x) :
    ContDiffAt ℝ ∞ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x := by
  let L (j : κ) : F →L[ℝ] ℂ := Complex.ofRealCLM.comp (B.coord j).toContinuousLinearMap
  have hL (j : κ) (i : Fin 2) : ContDiffAt ℝ ∞ (fun y => L j (v y i)) x :=
    (L j).contDiff.contDiffAt.comp x (hv i)
  have h : ContDiffAt ℝ ∞
      (fun y => ∑ t : Fin 2 → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
        (L (t 0) (v y 0) * L (t 1) (v y 1))) x :=
    ContDiffAt.sum (s := Finset.univ) (fun t _ => (hW t).mul ((hL (t 0) 0).mul (hL (t 1) 1)))
  have he : (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) =
    (fun y => ∑ t : Fin 2 → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
      (L (t 0) (v y 0) * L (t 1) (v y 1))) := by
    funext y
    change W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i) =
      ∑ t : Fin 2 → κ, cxActualAltCoeff (B.baseChange ℂ) (W y) t *
        ((B.coord (t 0) (v y 0) : ℂ) * (B.coord (t 1) (v y 1) : ℂ))
    rw [cx_actual_alt_eval_real_lift_via_word B (W y)]
    simp only [Fin.prod_univ_two]
  rwa [he]

end Evaluation

section Chart
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

theorem cx_actual_native_two_pull_chart_eqOn_real (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeAltField F N 2)
    (a : M) (b : N) (v : Fin 2 → E) :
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
  have HE := congrArg (fun A : ActualAlt (Fin 2) (Cx E) =>
    A (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) H
  exact HE.trans (cx_alt_real_pull_tmul (fderiv ℝ G z).toLinearMap
    (cxActualAtlasFormInChart F N b w (G z)) (fun _ => 1) v)

end Chart

#print axioms cx_actual_two_moving_real_eval_contDiffAt
#print axioms cx_actual_native_two_pull_chart_eqOn_real

end CannasHarness.Chapter14ActualComplexification
