import CannasHarness.CodexAIGCChapter27MomentComponentChartHessian
import CannasHarness.ActualRegularPartialSlices
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch27MomentRegularPartialSlices

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27ActualRegularPartialSlices

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- True partial momentum level: open regular boxes, exact height intervals,
path-connected slices, and sections through any point of an open overlap. -/
theorem moment_regular_partialLevel_open_section_and_slices {I : Type*} [Fintype I] (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X : TorusVector n) (Y : I → TorusVector n) (p : M)
      (L : E →L[ℝ] (I → ℝ)) (l : E →L[ℝ] ℝ),
      HasFDerivAt (fun y i ↦ componentInChart μ (Y i) p y) L (chartAt E p p) →
      HasFDerivAt (componentInChart μ X p) l (chartAt E p p) →
      Surjective L → (∃ v ∈ L.ker, l v ≠ 0) →
      let f : M → I → ℝ := fun q i ↦ μ q (Y i)
      let H : M → ℝ := fun q ↦ μ q X
      let S : Set M := {q | f q = f p}
      let pS : S := ⟨p, rfl⟩
      let h : S → ℝ := fun q ↦ H q
      ∀ U : Set S, IsOpen U → pS ∈ U →
        ∃ (V : Set S) (d : ℝ), 0 < d ∧ IsOpen V ∧ pS ∈ V ∧ V ⊆ U ∧
          IsPathConnected V ∧ h '' V = Ioo (H p - d) (H p + d) ∧
          (∃ σ : ℝ → S, ContinuousOn σ (h '' V) ∧ σ (H p) = pS ∧
            ∀ t ∈ h '' V, σ t ∈ V ∧ h (σ t) = t) ∧
          (∀ b : ℝ, {q ∈ V | h q = b}.Nonempty → IsPathConnected {q ∈ V | h q = b}) ∧
          ∀ q ∈ V, ∀ O : Set S, IsOpen O → q ∈ O →
            ∃ (r : ℝ) (γ : ℝ → S), 0 < r ∧
              ContinuousOn γ (Ioo (h q - r) (h q + r)) ∧ γ (h q) = q ∧
              ∀ t ∈ Ioo (h q - r) (h q + r), γ t ∈ O ∧ h (γ t) = t  := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X Y p L l df dh hL hl
  let f : M → I → ℝ := fun q i ↦ μ q (Y i)
  let H : M → ℝ := fun q ↦ μ q X
  have hs (A : TorusVector n) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q ↦ μ q A) :=
    (ContinuousLinearMap.apply ℝ ℝ A).contDiff.contMDiff.comp hm.smooth
  have hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, I → ℝ) ∞ f :=
    contMDiff_pi_space.mpr (fun i ↦ hs (Y i))
  exact actual_partialLevel_open_section_and_slices f H p hf (hs X) L l df dh hL hl

end CannasHarness.Smooth.Ch27MomentRegularPartialSlices
