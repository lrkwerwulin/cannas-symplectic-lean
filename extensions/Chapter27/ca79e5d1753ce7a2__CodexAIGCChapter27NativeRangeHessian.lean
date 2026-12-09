import CannasHarness.CodexAIGCChapter27NativeRangeNormal

/-! The real scalar moment component has a nondegenerate preferred-chart
Hessian on the actual generator range used in §27.1's normal space. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeRangeHessian

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentComponentChartHessian
open Ch27MomentComponentChartFundamental Ch27MomentComponentLocalKernelNormal
open Ch27NativeRangeNormal Ch27MomentComponentGeneratorSkewAdjoint

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actualMomentHessian_generatorRange_nondegenerate (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let e := chartAt E p
      let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
      let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)
      let N := D.toLinearMap.range
      B.ker = D.ker ∧ (∀ u v : E, B u v = B v u) ∧ IsCompl B.ker N ∧
        ∀ u : N, (∀ v : N, B (u : E) (v : E) = 0) → u = 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let e := chartAt E p
  let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
  let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) (e p)
  let N := D.toLinearMap.range
  have hzero : ψ.fundamental X p = 0 :=
    (torus_fundamental_zero_iff_fixed_oneParameter_closure n ψ X p).mpr
      ((torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).mp hp)
  have hBK : B.ker = D.ker :=
    componentInChart_hessian_ker_eq_linearized_fundamental_ker ψ w μ hm X p hzero
  have hs : ∀ u v : E, B u v = B v u := by
    let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hL : ContMDiff 𝓘(ℝ,TorusVector n →L[ℝ] ℝ) 𝓘(ℝ,ℝ) ∞ (L : (TorusVector n →L[ℝ] ℝ) → ℝ) :=
      L.contDiff.contMDiff
    have hM : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M ↦ μ q X) := hL.comp hm.smooth
    have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := contMDiffOn_chart_symm
    have hf : ContDiffOn ℝ ∞ (componentInChart μ X p) e.target :=
      (hM.comp_contMDiffOn he).contDiffOn
    have hx : e p ∈ e.target := e.map_source (mem_chart_source E p)
    have hc : ContDiffAt ℝ ∞ (componentInChart μ X p) (e p) :=
      hf.contDiffAt (e.open_target.mem_nhds hx)
    have hh : IsSymmSndFDerivAt ℝ (componentInChart μ X p) (e p) :=
      hc.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
    exact hh
  obtain ⟨A, _, hPos, _, hSkew, _, _⟩ := actualMomentCriticalGenerator_skew n ψ w μ hm hψ X p hp
  have hDN : IsCompl D.ker N := generator_ker_isCompl_range A D hPos hSkew
  have hBN : IsCompl B.ker N := hBK.symm ▸ hDN
  exact ⟨hBK,hs,hBN,fun u hu ↦ symmetricBilinear_complement_nondegenerate B hs N hBN u hu⟩

end CannasHarness.Smooth.Ch27NativeRangeHessian
