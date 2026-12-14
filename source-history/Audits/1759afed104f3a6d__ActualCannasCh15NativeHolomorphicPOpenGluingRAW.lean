import CannasHarness.Chapter15ActualHolomorphicPChartKernel

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open ChartedSpace TopologicalSpace Module
open scoped Manifold ContDiff
open CannasHarness.Chapter14ActualComplexification

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ ι : Type*} [Fintype κ]

theorem actualCannasCh15Raw_holomorphic_p_actual_nested_coefficients (p : ℕ)
    (B : Basis κ ℂ (Cx E)) {U V : Opens M} (hUV : U ≤ V)
    (w : cxActualNativeHolomorphicPSections E V p) (a : U) (t : Fin p → κ) :
    DifferentiableOn ℂ (fun y =>
      cxActualAtlasFormInChart E U a
        (fun x => w.val.val (Opens.inclusion hUV x)) y (fun j => B (t j)))
      (chartAt E a).target := by
  let u := cxActualNativeHolomorphicPOpenRestrict E M p hUV w
  exact ((cx_actual_native_p_zero_bar_zero_iff_holomorphic_chart_coeff E U B u.val).mp u.property) a t

theorem actualCannasCh15Raw_holomorphic_at_least_three_local_glue (r : ℕ)
    (B : Basis κ ℂ (Cx E)) (U : ι → Opens M) (hc : ∀ x : M, ∃ i, x ∈ U i)
    (w : (i : ι) → cxActualNativeSmoothBidegree E (U i) (r+3) 0)
    (hHol : ∀ (i : ι) (a : U i) (t : Fin (r+3) → κ),
      DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E (U i) a (w i).val y
        (fun j => B (t j))) (chartAt E a).target)
    (hOverlap : cxActualOpenCoverFieldCompatible E M U (fun i => (w i).val)) :
    ∃! g : cxActualNativeSmoothBidegree E M (r+3) 0,
      (∀ (a : M) (t : Fin (r+3) → κ),
        DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E M a g.val y (fun j => B (t j)))
          (chartAt E a).target) ∧
      ∀ (i : ι) (x : U i), g.val x.val = (w i).val x :=
  cx_actual_native_holomorphic_p_coefficients_unique_glue E M B U hc w hHol hOverlap

end

#print axioms actualCannasCh15Raw_holomorphic_p_actual_nested_coefficients
#print axioms actualCannasCh15Raw_holomorphic_at_least_three_local_glue
