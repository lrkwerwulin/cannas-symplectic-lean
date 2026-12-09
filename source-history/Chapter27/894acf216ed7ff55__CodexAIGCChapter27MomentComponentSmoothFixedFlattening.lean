import CannasHarness.CodexAIGCChapter27MomentComponentAveragedChartSmoothInverse

/-! Cannas da Silva, January 2006, Homework 21(2–3), pp.174–175,
PDF182:b004 and PDF183:b001–b002. The true native real-flow fixed
locus is flattened to the actual generator kernel by a smooth
ambient chart on a common inverse/chart neighborhood. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentComponentSmoothFixedFlattening

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian
open Ch27MomentComponentAveragedChartDerivative Ch27MomentComponentFixedLocusLocalization
open Ch27MomentComponentAveragedChartSmoothInverse

section Compose

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Smoothness of the genuine preferred-chart composition and its
genuine inverse survives open restriction on their respective domains. -/
theorem smoothPreferredChartCompose_restrOpen (p : M) (J : OpenPartialHomeomorph E E)
    (hJ : ContDiffOn ℝ ∞ (J : E → E) J.source)
    (hJs : ContDiffOn ℝ ∞ (J.symm : E → E) J.target)
    (W : Set M) (hW : IsOpen W) :
    let τ := ((chartAt E p).trans J).restrOpen W hW
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ : M → E) τ.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ.symm : E → M) τ.target := by
  let e := chartAt E p
  let Θ := e.trans J
  let τ := Θ.restrOpen W hW
  have he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e : M → E) e.source := contMDiffOn_chart
  have hes : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm : E → M) e.target := contMDiffOn_chart_symm
  have heS : Θ.source ⊆ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_subset_left
  have heJ : MapsTo e Θ.source J.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ h ↦ h.2
  have hJT : Θ.target ⊆ J.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact inter_subset_left
  have hJe : MapsTo J.symm Θ.target e.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ h ↦ h.2
  have hτS : τ.source ⊆ Θ.source := by
    change Θ.source ∩ W ⊆ Θ.source
    exact inter_subset_left
  have hτT : τ.target ⊆ Θ.target := by
    change Θ.target ∩ Θ.symm ⁻¹' W ⊆ Θ.target
    exact inter_subset_left
  have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (J ∘ e) Θ.source :=
    hJ.contMDiffOn.comp (he.mono heS) heJ
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e.symm ∘ J.symm) Θ.target :=
    hes.comp (hJs.contMDiffOn.mono hJT) hJe
  exact ⟨hf.mono hτS, hi.mono hτT⟩

end Compose

section Actual

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The actual real-flow fixed locus has exactly its native generator
kernel as the local linear model in a genuine smooth ambient
coordinate map and inverse. This is a local flattening, not yet
a constructed manifold structure on the global fixed locus. -/
theorem actualMomentSmoothFixedLocus_flattening (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let e := chartAt E p
      let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
      let D := fderiv ℝ (fundamentalInChart ψ X p) (e p)
      let Fix := {q : M | ∀ t : ℝ, ψ.action (periodOneTorusOneParameter X t) q = q}
      ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        EqOn (τ : M → E) (A ∘ e) τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ : M → E) τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ.symm : E → M) τ.target ∧
        (∀ q ∈ τ.source, q ∈ Fix ↔ τ q ∈ D.ker) ∧
        τ '' (τ.source ∩ Fix) = τ.target ∩ (D.ker : Set E) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp
  let e := chartAt E p
  let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
  let D : E →L[ℝ] E := fderiv ℝ (fundamentalInChart ψ X p) (e p)
  let Fix : Set M := {q | ∀ t : ℝ, ψ.action (periodOneTorusOneParameter X t) q = q}
  obtain ⟨χ,hpχ,h0χ,hχ,hflow,_,_⟩ :=
    actualMomentAveragedChart_fixedLocus_image n ψ w μ hm X p hp
  obtain ⟨J,hJA,hxJ,_,_,_,hJ,hJs⟩ :=
    actualMomentAveragedChartInCoordinates_smoothLocalInverse n ψ w μ hm X p hp
  let Θ := e.trans J
  let τ := Θ.restrOpen χ.source χ.open_source
  have hS : τ.source = Θ.source ∩ χ.source := rfl
  have hpΘ : p ∈ Θ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source E p,hxJ⟩
  have hpτ : p ∈ τ.source := hS.symm ▸ ⟨hpΘ,hpχ⟩
  have hτχ : τ.source ⊆ χ.source := by
    rw [hS]
    exact inter_subset_right
  have hτ : EqOn (τ : M → E) (A ∘ e) τ.source := by
    intro q _
    change J (e q) = A (e q)
    exact congrFun hJA (e q)
  have hcongr (q : M) (hq : q ∈ τ.source) : τ q = χ q :=
    (hτ hq).trans (hχ (hτχ hq)).symm
  have h0 : τ p = 0 := (hcongr p hpτ).trans h0χ
  have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ : M → E) τ.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (τ.symm : E → M) τ.target :=
    smoothPreferredChartCompose_restrOpen p J hJ hJs χ.source χ.open_source
  have hfix (q : M) (hq : q ∈ τ.source) : q ∈ Fix ↔ τ q ∈ D.ker := by
    rw [hcongr q hq]
    exact hflow q (hτχ hq)
  have himage : τ '' (τ.source ∩ Fix) = τ.target ∩ (D.ker : Set E) := by
    ext u
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨τ.map_source hq.1,(hfix q hq.1).mp hq.2⟩
    · rintro ⟨hu,hDu⟩
      let q := τ.symm u
      have hq : q ∈ τ.source := τ.map_target hu
      have hqu : τ q = u := τ.right_inv hu
      have hDq : τ q ∈ D.ker := hqu.symm ▸ hDu
      exact ⟨q,⟨hq,(hfix q hq).mpr hDq⟩,hqu⟩
  exact ⟨τ,hpτ,h0,hτ,hs.1,hs.2,hfix,himage⟩

end Actual

end CannasHarness.Smooth.Ch27MomentComponentSmoothFixedFlattening
