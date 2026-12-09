import CannasHarness.ActualMomentMultiplier
import CannasHarness.JointPartialLevelNormal

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch27CorrectedJointPartialLevel

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualMomentMultiplier
open Ch27ActualNormalDescent Ch27ActualPartialChartHessian Ch27JointPartialLevelNormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The true scalar height on the fixed partial level is realized by the corrected
component. A common actual chart carries both the normalized partial-level coordinate and the unique normal Hessian. -/
theorem corrected_regular_partial_level_normal_chart {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      Surjective L →
      (∀ v ∈ L.ker, fderiv ℝ (componentInChart μ X p) (chartAt E p p) v = 0) →
      ∃ a : I → ℝ, let Z := X - ∑ i, a i • Y i
        let D := fderiv ℝ (fundamentalInChart ψ Z p) (chartAt E p p)
        (∀ q : M, (∀ i, μ q (Y i) = μ p (Y i)) →
          μ q Z - μ p Z = μ q X - μ p X) ∧
        ∃ κ : OpenPartialHomeomorph M (D.ker × D.toLinearMap.range),
          p ∈ κ.source ∧ κ p = 0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,D.ker × D.toLinearMap.range) ∞ κ κ.source ∧
          ContMDiffOn 𝓘(ℝ,D.ker × D.toLinearMap.range) 𝓘(ℝ,E) ∞ κ.symm κ.target ∧
          HasNormalDescent
            (fun (y : D.ker × D.toLinearMap.range) (i : I) ↦ μ (κ.symm y) (Y i))
            (fun (y : D.ker × D.toLinearMap.range) ↦ μ (κ.symm y) Z) ∧
          HasPartialLevelC2Hessian
            (fun (y : D.ker × D.toLinearMap.range) (i : I) ↦ μ (κ.symm y) (Y i))
            (fun (y : D.ker × D.toLinearMap.range) ↦ μ (κ.symm y) Z) κ.target
            (fun y ↦ (show E →L[ℝ] ℝ from
              mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q Z) (κ.symm y)) = 0) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X Y p L hL hsur hcrit
  obtain ⟨a,hp,heq⟩ := actual_moment_multiplier ψ w μ hm X Y p L hL hsur hcrit
  let Z := X - ∑ i, a i • Y i
  let d : E →ₗ[ℝ] (I → ℝ) := LinearMap.pi
    (fun i ↦ (fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p)).toLinearMap)
  have hproj (i : I) :
      (ContinuousLinearMap.proj i).comp L =
        fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p) :=
    (((ContinuousLinearMap.proj i).hasFDerivAt.comp (chartAt E p p) hL).fderiv).symm
  have hd : Surjective d := by
    intro b
    obtain ⟨v,hv⟩ := hsur b
    refine ⟨v,funext fun i ↦ ?_⟩
    change fderiv ℝ (componentInChart μ (Y i) p) (chartAt E p p) v = b i
    rw [← hproj i, ContinuousLinearMap.comp_apply, hv]
    rfl
  refine ⟨a,heq,?_⟩
  exact actual_regular_partial_level_normal_chart n ψ w μ hm hψ Z Y p hp hd

end CannasHarness.Smooth.Ch27CorrectedJointPartialLevel
