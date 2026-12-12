import CannasHarness.Chapter27ActualRegularLeafDerivativeSplit
import CannasHarness.Chapter27ActualMomentRankInfinitesimalKernel
import CannasHarness.Chapter27ActualIntegerTransposeMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf
open Ch27IntegerSubtorus Ch27NativeMomentRegularity
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The ACTUAL fixed integer-matrix lower moment is an original smooth
constraint in the original manifold, not an independently chosen map. -/
theorem actual_lower_moment_contMDiff (A : I → J → ℤ)
    (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) ∞ μ) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) ∞
      (fun q => integerTransposeCovector A (μ q)) :=
  (((ContinuousLinearMap.compL ℝ (CircleProductModel J) (CircleProductModel I) ℝ).flip
      (integerMatrixCLM A)).contDiff.contMDiff).comp hμ

/-- True constrained criticality is equivalent to an actual ORIGINAL
ambient moment height vanishing to first order, after subtracting a
genuine lower Lie direction. Its literal difference is constant on the
actual constraint level. No constrained critical or derivative
calculation is assumed in the ambient normal-form theorem. -/
theorem actual_original_lower_leaf_lagrange (A : I → J → ℤ)
    (μ : M → CircleProductModel I →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) ∞ μ)
    (X : CircleProductModel I) (p : M)
    (hR : Surjective (show E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) from
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ)
        (fun q => integerTransposeCovector A (μ q)) p)) :
    let P := fun q => integerTransposeCovector A (μ q)
    let D : E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) :=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p
    (∀ u : E, D u=0 → B u=0) ↔
      ∃ Y : CircleProductModel J,
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q (X-integerMatrixCLM A Y)) p=0 ∧
        ∀ q : M, P q=P p → μ q X-μ p X =
          μ q (X-integerMatrixCLM A Y)-μ p (X-integerMatrixCLM A Y) := by
  let P : M → CircleProductModel J →L[ℝ] ℝ := fun q => integerTransposeCovector A (μ q)
  let D : E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) :=
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p
  have hP := actual_lower_moment_contMDiff A μ hμ
  have hId (Y : CircleProductModel J) :
      (fun q => μ q (X-integerMatrixCLM A Y)) =
        (fun q => μ q X) - (fun q => P q Y) := by
    funext q
    exact (μ q).map_sub X (integerMatrixCLM A Y)
  have hD (Y : CircleProductModel J) :
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ)
        (fun q => μ q (X-integerMatrixCLM A Y)) p) =
      B - (ContinuousLinearMap.apply ℝ ℝ Y).comp D := by
    rw [hId]
    exact (mfderiv_sub ((hμ.clm_apply contMDiff_const).mdifferentiableAt (by simp))
      ((hP.clm_apply contMDiff_const).mdifferentiableAt (by simp))).trans
      (congrArg (fun L : E →L[ℝ] ℝ => B-L) (actual_native_moment_component_derivative P hP Y p))
  constructor
  · intro h
    obtain ⟨lam,hlam⟩ := (actual_ker_vanishing_iff_multiplier D hR B).mp h
    obtain ⟨Y,hY⟩ := actual_native_dual_multiplier_evaluation lam
    refine ⟨Y,?_,?_⟩
    · exact (hD Y).trans (sub_eq_zero.mpr (hlam.trans (ContinuousLinearMap.ext fun u => hY (D u))))
    · intro q hq
      rw [(μ q).map_sub,(μ p).map_sub]
      have hEq : μ q (integerMatrixCLM A Y)=μ p (integerMatrixCLM A Y) :=
        congrArg (fun L : CircleProductModel J →L[ℝ] ℝ => L Y) hq
      rw [hEq]
      ring
  · rintro ⟨Y,hY,_hConst⟩ u hu
    have he : B = (ContinuousLinearMap.apply ℝ ℝ Y).comp D :=
      sub_eq_zero.mp ((hD Y).symm.trans hY)
    change B u=0
    rw [he,ContinuousLinearMap.comp_apply,show D u=0 from hu,map_zero]

#print axioms actual_lower_moment_contMDiff
#print axioms actual_original_lower_leaf_lagrange
end CannasHarness.Smooth.Ch27ActualRegularLeaf
