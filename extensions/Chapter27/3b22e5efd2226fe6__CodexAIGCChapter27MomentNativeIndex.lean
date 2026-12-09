import CannasHarness.CodexAIGCChapter27MomentHessianParity
import CannasHarness.CodexAIGCChapter27NativeInertiaFromSpectral

noncomputable section

open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentNativeIndex

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27MomentComponentChartFundamental Ch27MomentHessianParity
open CannasHarness.Chapter27NativeInertiaFromSpectral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Restrict the native continuous Hessian to the given linear normal space. -/
def normalBilinear (N : Submodule ℝ E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    N →ₗ[ℝ] Module.Dual ℝ N :=
  LinearMap.mk₂ ℝ (fun (u v : N) ↦ L (u : E) (v : E))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The exact quadratic form of the native Hessian on the generator range. -/
def normalQuadratic (N : Submodule ℝ E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    QuadraticForm ℝ N :=
  LinearMap.BilinMap.toQuadraticMap (normalBilinear N L)

omit [FiniteDimensional ℝ E] in
theorem normalQuadratic_apply (N : Submodule ℝ E) (L : E →L[ℝ] E →L[ℝ] ℝ) (v : N) :
    normalQuadratic N L v = L (v : E) (v : E) := rfl

/-- Intrinsic Morse index and coindex on the genuine preferred-chart
normal range are even for every native scalar moment component. -/
theorem actualMomentHessian_native_index_coindex_even (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let x := (chartAt E p) p
      let D := fderiv ℝ (fundamentalInChart ψ X p) x
      let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) x
      let Q := normalQuadratic D.toLinearMap.range B
      Even (sigNeg Q) ∧ Even (sigPos Q) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let x := (chartAt E p) p
  let D := fderiv ℝ (fundamentalInChart ψ X p) x
  let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) x
  let N := D.toLinearMap.range
  obtain ⟨A,T,hAs,hAp,_,_,hP,hS,hNeg,hPos⟩ :=
    actualMomentHessian_even_signed_spectral_dimensions n ψ w μ hm hψ X p hp
  have hpos (u : N) (hu : u ≠ 0) : 0 < normalBilinear N A u u :=
    hAp (u : E) (fun h ↦ hu (Subtype.ext h))
  have h := intrinsic_inertia_eq_spectral (normalBilinear N A) (normalBilinear N B) T
    (fun u v ↦ hAs u v) hpos hP hS
  exact ⟨h.2.symm ▸ hNeg, h.1.symm ▸ hPos⟩

end CannasHarness.Smooth.Ch27MomentNativeIndex
