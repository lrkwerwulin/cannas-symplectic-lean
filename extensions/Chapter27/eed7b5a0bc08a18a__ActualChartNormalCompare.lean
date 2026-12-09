import CannasHarness.CodexAIGCChapter27FlatChartKernel
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
noncomputable section
open Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ActualChartNormalCompare

open Ch27LocalChartDerivativeEquiv Ch27LocalChartHessian

variable {E M K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The derivative of this same chart, projected along the ambient Hessian
radical, identifies the normal block with the old chart restriction. -/
theorem actual_chart_normal_compare
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) (p : M)
    (hp : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p : E →L[ℝ] ℝ) = 0)
    (N : Submodule ℝ E) (κ : OpenPartialHomeomorph M (K × N))
    (hκp : p ∈ κ.source) (hκ0 : κ p = 0)
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ κ.symm κ.target) :
    let e := chartAt E p
    let B := fderiv ℝ (fderiv ℝ (H ∘ e.symm)) (e p)
    let C := fderiv ℝ (fderiv ℝ (H ∘ κ.symm)) 0
    IsCompl B.ker N →
    (∀ u v, B u v = B v u) →
    (∀ u : N, (∀ v : N, C (0,u) (0,v) = 0) → u = 0) →
    ∃ A : (K × N) ≃L[ℝ] E,
      A.toContinuousLinearMap = fderiv ℝ ((e : M → E) ∘ κ.symm) 0 ∧
      ∃ a : N ≃L[ℝ] N,
        (∀ u : N, ∃ k ∈ B.ker, A (0,u) = k + (a u : E)) ∧
        ∀ u v : N, C (0,u) (0,v) = B (a u : E) (a v : E) := by
  intro e B C hc hs hN
  obtain ⟨A, hA, _⟩ := actualChartTransition_derivativeEquiv p κ hκp hκ hκs
  have hAz : A.toContinuousLinearMap = fderiv ℝ ((e : M → E) ∘ κ.symm) 0 := by
    simpa only [hκ0, e] using hA
  have hC (u v : K × N) : C u v = B (A u) (A v) := by
    have hh := critical_hessian_in_local_chart H hH p hp κ hκp hκs u v
    dsimp only at hh
    rw [hκ0] at hh
    simpa only [← hAz, e, B, C, ContinuousLinearEquiv.coe_coe] using hh
  let P := N.projectionOnto B.ker hc.symm
  let L := P.comp (A.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ K N))
  have hLi : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hu' : A (0,u) ∈ B.ker :=
      (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).mp hu
    apply hN u
    intro v
    rw [hC]
    have hz : B (A (0,u)) = 0 := hu'
    rw [hz]
    rfl
  let a : N ≃L[ℝ] N := (L.linearEquivOfInjective hLi rfl).toContinuousLinearEquiv
  have hk (u : N) : A (0,u) - (a u : E) ∈ B.ker :=
    N.sub_projection_mem hc.symm (A (0,u))
  have hb (u : N) : B (A (0,u)) = B (a u : E) := by
    have hz : B (A (0,u) - (a u : E)) = 0 := hk u
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  refine ⟨A, hAz, a, fun u ↦ ⟨_, hk u, (sub_add_cancel _ _).symm⟩, ?_⟩
  intro u v
  calc
    _ = B (A (0,u)) (A (0,v)) := hC _ _
    _ = B (a u : E) (A (0,v)) :=
      congrArg (fun f : E →L[ℝ] ℝ ↦ f (A (0,v))) (hb u)
    _ = B (A (0,v)) (a u : E) := hs _ _
    _ = B (a v : E) (a u : E) :=
      congrArg (fun f : E →L[ℝ] ℝ ↦ f (a u : E)) (hb v)
    _ = B (a u : E) (a v : E) := hs _ _

end CannasHarness.Smooth.Ch27ActualChartNormalCompare
