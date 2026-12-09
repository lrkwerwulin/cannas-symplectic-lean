import CannasHarness.CodexAIGCChapter27FlatChartKernel

/-! The chart for the actual moment component has exactly the tangent radical
and a nondegenerate normal Hessian, on the same chart as the critical locus. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentFlatCombined
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian
open Ch27NativeRangeNormal Ch27NativeRangeHessian Ch27FlatChartKernel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actualMomentCriticalLocus_flatChart_normalHessian (n : ℕ) :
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
      IsCompl K N ∧
        ∃ κ : OpenPartialHomeomorph M (K × N), p ∈ κ.source ∧ κ p = 0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
          ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
          (∀ q ∈ κ.source, (show E →L[ℝ] ℝ from
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q) = 0 ↔ (κ q).2 = 0) ∧
          let C := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
          let T := (LinearMap.inl ℝ K N).range
          let R := (LinearMap.inr ℝ K N).range
          C.ker = T ∧ IsCompl C.ker R ∧
            ∀ u : R, (∀ v : R, C (u : K × N) (v : K × N) = 0) → u = 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  obtain ⟨hKN, κ, hpκ, h0, hκ, hκs, hflat⟩ :=
    actualMomentCriticalLocus_nativeRangeNormal n ψ w μ hm hψ X p hp
  obtain ⟨hBD, hsym, _, _⟩ :=
    actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M ↦ μ q X) :=
    L.contDiff.contMDiff.comp hm.smooth
  refine ⟨hKN, κ, hpκ, h0, hκ, hκs, hflat, ?_⟩
  apply chartHessian_ker_eq_tangent_and_normal_nondegenerate
    _ hH κ p hpκ h0 hκ hκs (fun q hq hq0 ↦ (hflat q hq).mpr hq0)
  · dsimp only
    exact congrArg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) hBD
  · exact hsym

end CannasHarness.Smooth.Ch27MomentFlatCombined
