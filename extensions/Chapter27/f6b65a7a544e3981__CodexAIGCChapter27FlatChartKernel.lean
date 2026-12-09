import CannasHarness.CodexAIGCChapter27FlatChartTangentRadical
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The exact radical in a genuine flat critical chart. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27FlatChartKernel

open Ch27LocalChartHessian Ch27LocalChartDerivativeEquiv
open Ch27FlatChartTangentRadical Ch27MomentComponentLocalKernelNormal

variable {E M K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def hessian_kernel_equiv_of_congruence
    (B : E →L[ℝ] E →L[ℝ] ℝ) (C : (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ)
    (A : (K × N) ≃L[ℝ] E) (h : ∀ u v, C u v = B (A u) (A v)) :
    C.ker ≃ₗ[ℝ] B.ker := by
  have hm (u : K × N) : u ∈ C.ker ↔ A u ∈ B.ker := by
    change C u = 0 ↔ B (A u) = 0
    constructor
    · intro hu
      apply ContinuousLinearMap.ext
      intro w
      obtain ⟨v, rfl⟩ := A.surjective w
      rw [← h]
      exact congrArg (fun f : (K × N) →L[ℝ] ℝ ↦ f v) hu
    · intro hu
      apply ContinuousLinearMap.ext
      intro v
      rw [h]
      exact congrArg (fun f : E →L[ℝ] ℝ ↦ f (A v)) hu
  apply A.toLinearEquiv.ofSubmodules C.ker B.ker
  ext w
  constructor
  · intro hw
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp hw
    exact huw ▸ (hm u).mp hu
  · intro hw
    obtain ⟨u, rfl⟩ := A.surjective w
    exact Submodule.mem_map.mpr ⟨u, (hm u).mpr hw, rfl⟩

variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ N]

theorem chartHessian_ker_eq_tangent_and_normal_nondegenerate
    (H : M → ℝ) (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H)
    (κ : OpenPartialHomeomorph M (K × N)) (p : M) (hp : p ∈ κ.source) (h0 : κ p = 0)
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 →
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q : E →L[ℝ] ℝ) = 0)
    (hdim :
      let e := chartAt E p
      let B := fderiv ℝ (fderiv ℝ (H ∘ (e.symm : E → M))) (e p)
      Module.finrank ℝ B.ker = Module.finrank ℝ K)
    (hsym :
      let e := chartAt E p
      let B := fderiv ℝ (fderiv ℝ (H ∘ (e.symm : E → M))) (e p)
      ∀ u v, B u v = B v u) :
    let C := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
    let T := (LinearMap.inl ℝ K N).range
    let R := (LinearMap.inr ℝ K N).range
    C.ker = T ∧ IsCompl C.ker R ∧
      ∀ u : R, (∀ v : R, C (u : K × N) (v : K × N) = 0) → u = 0 := by
  let e := chartAt E p
  let B := fderiv ℝ (fderiv ℝ (H ∘ (e.symm : E → M))) (e p)
  let C := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
  let T := (LinearMap.inl ℝ K N).range
  let R := (LinearMap.inr ℝ K N).range
  have hp0 := hcrit p hp (by simp [h0])
  obtain ⟨A, hA, _⟩ := actualChartTransition_derivativeEquiv p κ hp hκ hκs
  have hc (u v : K × N) : C u v = B (A u) (A v) := by
    have ht := critical_hessian_in_local_chart H hH p hp0 κ hp hκs u v
    dsimp only at ht hA
    rw [← hA] at ht
    simpa only [h0, B, C, e, ContinuousLinearEquiv.coe_coe] using ht
  have ht : T ≤ C.ker := by
    intro u hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hu
    exact chartHessian_tangent_eq_zero H hH κ p hp h0 hκs hcrit v
  have hT : Module.finrank ℝ T = Module.finrank ℝ K :=
    LinearMap.finrank_range_of_inj LinearMap.inl_injective
  have hEq : C.ker = T :=
    (Submodule.eq_of_le_of_finrank_le ht
      (le_of_eq ((hessian_kernel_equiv_of_congruence B C A hc).finrank_eq.trans
        (hdim.trans hT.symm)))).symm
  have hComp : IsCompl C.ker R := by
    rw [hEq]
    exact LinearMap.isCompl_range_inl_inr
  refine ⟨hEq, hComp, ?_⟩
  exact symmetricBilinear_complement_nondegenerate C
    (fun u v ↦ (hc u v).trans ((hsym (A u) (A v)).trans (hc v u).symm)) R hComp

end CannasHarness.Smooth.Ch27FlatChartKernel
