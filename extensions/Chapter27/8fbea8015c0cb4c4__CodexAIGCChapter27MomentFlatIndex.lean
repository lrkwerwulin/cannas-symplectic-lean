import CannasHarness.CodexAIGCChapter27MomentNativeIndex
import CannasHarness.CodexAIGCChapter27MomentFlatCombined
import CannasHarness.CodexAIGCChapter27NormalInertiaCongruence
import CannasHarness.CodexAIGCChapter27LocalChartDerivativeEquiv

noncomputable section

open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentFlatIndex

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27MomentComponentChartFundamental
open Ch27MomentNativeIndex Ch27MomentFlatCombined Ch27NativeRangeHessian
open Ch27LocalChartHessian Ch27LocalChartDerivativeEquiv
open CannasHarness.Chapter27NormalInertiaCongruence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private def asAlgebraic (B : E →L[ℝ] E →L[ℝ] ℝ) :
    E →ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.mk₂ ℝ (fun (u v : E) ↦ B u v)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The genuine flattened chart inherits the same intrinsic signed
indices as the preferred chart after projection along the actual radical. -/
theorem actualMomentHessian_flat_index_even (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H : M → ℝ := fun q ↦ μ q X
      let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
      let K := D.ker
      let N := D.toLinearMap.range
      ∃ (κ : OpenPartialHomeomorph M (K × N)) (Q : QuadraticForm ℝ N),
        p ∈ κ.source ∧ κ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
        (∀ z : N, Q z = (1/2 : ℝ) *
          (fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0 (0,z) (0,z))) ∧
        Even (sigNeg Q) ∧ Even (sigPos Q) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let H : M → ℝ := fun q ↦ μ q X
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) ((chartAt E p) p)
  obtain ⟨hKN,κ,hpκ,h0,hκ,hκs,_,hCker,_,_⟩ :=
    actualMomentCriticalLocus_flatChart_normalHessian n ψ w μ hm hψ X p hp
  let C := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
  obtain ⟨A,hA,_⟩ := actualChartTransition_derivativeEquiv p κ hpκ hκ hκs
  obtain ⟨hBK,hSym,_,_⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hCB (u v : K × N) : C u v = B (A u) (A v) := by
    have h := actualMomentHessian_in_local_chart n ψ w μ hm X p hp κ hpκ hκs u v
    dsimp only at h hA
    rw [h0] at hA
    rw [h0, ← hA] at h
    exact h
  let F : N →ₗ[ℝ] E := A.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ K N)
  have hf (u : N) (hu : F u ∈ K) : u = 0 := by
    have hBu : B (A (0,u)) = 0 := by
      have hmem : A (0,u) ∈ B.ker := hBK.symm ▸ hu
      exact hmem
    have hc : C (0,u) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [hCB,hBu]
      rfl
    have hl : ((0,u) : K × N) ∈ (LinearMap.inl ℝ K N).range := hCker ▸ hc
    obtain ⟨b,hb⟩ := hl
    exact (congrArg Prod.snd hb).symm
  have hRad : K ≤ (asAlgebraic B).ker := by
    intro u hu
    have hmem : u ∈ B.ker := hBK.symm ▸ hu
    have h0' : B u = 0 := hmem
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun h0' v
  let Q₀ := pullQuadratic (asAlgebraic B) F
  let Q : QuadraticForm ℝ N := (1/2 : ℝ) • Q₀
  have he : QuadraticMap.Equivalent Q₀ (normalQuadratic N B) :=
    equivalent_along_radical (asAlgebraic B) K N hKN hRad hSym F hf
  have hscale := equivalent_pos_smul Q₀ (s := (1/2 : ℝ)) (by norm_num)
  have hn := actualMomentHessian_native_index_coindex_even n ψ w μ hm hψ X p hp
  refine ⟨κ,Q,hpκ,h0,hκ,hκs,?_,?_⟩
  · intro z
    change (1/2 : ℝ) * B (A (0,z)) (A (0,z)) = (1/2 : ℝ) * C (0,z) (0,z)
    rw [hCB]
  · change Even (sigNeg ((1/2 : ℝ) • Q₀)) ∧ Even (sigPos ((1/2 : ℝ) • Q₀))
    rw [hscale.sigNeg_eq,hscale.sigPos_eq,he.sigNeg_eq,he.sigPos_eq]
    exact hn

end CannasHarness.Smooth.Ch27MomentFlatIndex
