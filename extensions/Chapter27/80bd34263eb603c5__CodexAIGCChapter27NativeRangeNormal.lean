import CannasHarness.CodexAIGCChapter27MomentComponentGeneratorSkewAdjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Cannas §27.1 / Homework 21: use the actual generator image as the normal
space to the actual critical locus, without a fixed global inner product. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeRangeNormal

theorem generator_ker_isCompl_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (D : E →L[ℝ] E)
    (hPos : ∀ u : E, u ≠ 0 → 0 < A u u)
    (hSkew : ∀ u v : E, A (D u) v + A u (D v) = 0) :
    IsCompl D.ker D.toLinearMap.range := by
  apply (Submodule.isCompl_iff_disjoint _ _ _).2
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨u, hu⟩ := hy
    change D u = x at hu
    change D x = 0 at hx
    have hz := hSkew u x
    rw [hu, hx, ContinuousLinearMap.map_zero, add_zero] at hz
    by_contra hn
    exact (ne_of_gt (hPos x hn)) hz
  · change Module.finrank ℝ E ≤
      Module.finrank ℝ D.toLinearMap.ker + Module.finrank ℝ D.toLinearMap.range
    simpa only [add_comm] using (LinearMap.finrank_range_add_finrank_ker D.toLinearMap).ge

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentCriticalLocus Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentComponentTangentRepresentation
open Ch27MomentComponentFixedLocusLocalization Ch27MomentComponentSmoothFixedFlattening
open Ch27MomentComponentLocalKernelNormal Ch27MomentComponentGeneratorSkewAdjoint

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actualMomentCriticalLocus_nativeRangeNormal (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
      let K := D.ker
      let N := D.toLinearMap.range
      IsCompl K N ∧
        ∃ κ : OpenPartialHomeomorph M (K × N), p ∈ κ.source ∧ κ p = 0 ∧
          ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
          ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
          ∀ q ∈ κ.source, (show E →L[ℝ] ℝ from
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z : M ↦ μ z X) q) = 0 ↔ (κ q).2 = 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  let H := torusGeneratedClosedSubgroup X
  obtain ⟨A, _, hPos, _, hSkew, _, _⟩ := actualMomentCriticalGenerator_skew n ψ w μ hm hψ X p hp
  have hKN : IsCompl K N := generator_ker_isCompl_range A D hPos hSkew
  obtain ⟨τ,hpτ,h0τ,_,hτ,hτs,hfix,_⟩ := actualMomentSmoothFixedLocus_flattening n ψ w μ hm X p hp
  obtain ⟨κ,hκ,h0,hκf,hκs,hk⟩ := smoothKernelChart_split τ hτ hτs K N hKN p h0τ
  refine ⟨hKN,κ,hκ.symm ▸ hpτ,h0,hκf,hκs,?_⟩
  intro q hq
  have hqτ : q ∈ τ.source := hκ ▸ hq
  have hsub : (∀ g ∈ closure (range (periodOneTorusOneParameter X)), ψ.action g q = q) ↔
      ∀ g : H, ψ.action (g : PeriodOneGroup n) q = q := by
    have hH : (H : Set (PeriodOneGroup n)) =
        closure (range (periodOneTorusOneParameter X)) := torusGeneratedClosedSubgroup_coe X
    constructor
    · intro hh g
      have hg : (g : PeriodOneGroup n) ∈ (H : Set (PeriodOneGroup n)) := g.property
      exact hh g (hH ▸ hg)
    · intro hh g hg
      have hg' : g ∈ (H : Set (PeriodOneGroup n)) := hH.symm ▸ hg
      exact hh ⟨g,hg'⟩
  exact (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X q).trans
    (hsub.trans ((actualRealFlowFixed_iff_closedGeneratedFixed n ψ X q).symm.trans
    ((hfix q hqτ).trans (hk q))))

end CannasHarness.Smooth.Ch27NativeRangeNormal
