import CannasHarness.CodexAIGCChapter27NativeRangeHessian
import CannasHarness.CodexAIGCChapter27GramHessianParity

noncomputable section

open Set ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentHessianParity

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentComponentChartHessian
open Ch27MomentComponentChartFundamental Ch27MomentComponentGeneratorSkewAdjoint
open Ch27NativeRangeHessian Ch27NativeRangeNormal Ch27MomentComponentOneParameterKernel
open CannasHarness.Chapter27GramHessianParity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private def restrictForm (N : Submodule ℝ E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    N →ₗ[ℝ] Module.Dual ℝ N :=
  LinearMap.mk₂ ℝ (fun (u v : N) ↦ L (u : E) (v : E))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The real preferred-chart Hessian on the generator's actual normal
range has even positive and negative spectral dimensions. The auxiliary
Gram form is the one obtained from the native tangent action. -/
theorem actualMomentHessian_even_signed_spectral_dimensions (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let x := (chartAt E p) p
      let D := fderiv ℝ (fundamentalInChart ψ X p) x
      let N := D.toLinearMap.range
      let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) x
      ∃ (A : E →L[ℝ] E →L[ℝ] ℝ) (T : N →ₗ[ℝ] N),
        (∀ u v : E, A u v = A v u) ∧ (∀ u : E, u ≠ 0 → 0 < A u u) ∧
        (∀ (t : ℝ) (u v : E), A (criticalChartTangentPath n ψ w μ hm X p hp t u)
          (criticalChartTangentPath n ψ w μ hm X p hp t v) = A u v) ∧
        Function.Injective T ∧
        (∀ u v : N, A (T u : E) (v : E) = B (u : E) (v : E)) ∧
        (∀ u v : N, A (T u : E) (v : E) = A (u : E) (T v : E)) ∧
        Even (Module.finrank ℝ (gramSpectralSpan T (fun r ↦ r < 0))) ∧
        Even (Module.finrank ℝ (gramSpectralSpan T (fun r ↦ 0 < r))) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let x := (chartAt E p) p
  let D := fderiv ℝ (fundamentalInChart ψ X p) x
  let N := D.toLinearMap.range
  let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) x
  let Ω := chartSymplecticLower w p x
  obtain ⟨A,hAs,hAp,hAk,hAd,_,hΩd⟩ := actualMomentCriticalGenerator_skew n ψ w μ hm hψ X p hp
  obtain ⟨_,hBs,_,hBn⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hKN : IsCompl D.ker N := generator_ker_isCompl_range A D hAp hAd
  have hdN : ∀ ⦃u : E⦄, u ∈ N → D.toLinearMap u ∈ N :=
    fun u _ ↦ ⟨u,rfl⟩
  let J : N →ₗ[ℝ] N := D.toLinearMap.restrict hdN
  have hJi : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hk : (u : E) ∈ D.ker := by
      change D (u : E) = 0
      exact congrArg Subtype.val hu
    exact Subtype.ext (Submodule.disjoint_def.mp hKN.disjoint (u : E) hk u.2)
  have hfix := (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).mp hp
  have hx : x ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hY : DifferentiableAt ℝ (fundamentalInChart ψ X p) x :=
    ((fundamentalInChart_contDiffOn ψ w μ hm X p).contDiffAt
      ((chartAt E p).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hB (u v : E) : B u v = Ω (D u) v := by
    change B u v = chartSymplecticLower w p x (D u) v
    rw [chartSymplecticLower_apply]
    exact periodOneTorus_componentInChart_hessian_at_fixed n ψ w μ hm X p hfix hY u v
  have hAd' (u v : N) : restrictForm N A (J u) v = - restrictForm N A u (J v) :=
    eq_neg_of_add_eq_zero_left (hAd (u : E) (v : E))
  have hBd' (u v : N) : restrictForm N B (J u) v = - restrictForm N B u (J v) := by
    change B (D (u : E)) (v : E) = - B (u : E) (D (v : E))
    rw [hB,hB]
    exact eq_neg_of_add_eq_zero_left (hΩd (D (u : E)) (v : E))
  obtain ⟨T,hT,hPair,hSelf,_,hNeg,hPos⟩ :=
    exists_gram_hessian_even_spectral (restrictForm N A) (restrictForm N B) J
      (fun u v ↦ hAs u v) (fun u hu ↦ hAp u (by exact fun h ↦ hu (Subtype.ext h)))
      (fun u v ↦ hBs u v) hBn hJi hAd' hBd'
  exact ⟨A,T,hAs,hAp,hAk,hT,hPair,hSelf,hNeg,hPos⟩

end CannasHarness.Smooth.Ch27MomentHessianParity
