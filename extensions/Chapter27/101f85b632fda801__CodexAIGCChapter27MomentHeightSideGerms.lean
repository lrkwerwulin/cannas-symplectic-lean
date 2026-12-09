import CannasHarness.CodexAIGCChapter27MomentActualAllSlices
import CannasHarness.CodexAIGCChapter27EvenQuadraticSection
import CannasHarness.CodexAIGCChapter27MomentRegularHeightSection
import CannasHarness.CodexAIGCChapter27SignedCentralGerms

noncomputable section

open Set ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentHeightSideGerms

open Ch27MomentRegularHeightSection
open CannasHarness.Chapter27SignedCentralGerms CannasHarness.Chapter27LocalHeightSigns
open CannasHarness.Chapter27SignatureEuclidean
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentActualAllSlices Ch27SmoothFlatMorse
open CannasHarness.Chapter27EvenQuadraticSection CannasHarness.Chapter27SignedHeightInterval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

/-- Expose the actual signed chart underlying the earlier critical
height-box proof, so that different points can use the very same chart. -/
theorem actualMomentComponent_critical_open_signed_chart (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H : M → ℝ := fun q ↦ μ q X
      ∃ (nPos nNeg : ℕ) (g : OpenPartialHomeomorph M
          ((fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)).ker ×
            (EuclideanSpace ℝ (Fin nPos) × EuclideanSpace ℝ (Fin nNeg)))),
        p ∈ g.source ∧ ∀ x ∈ g.source, H x - H p = signedHeight (g x) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  dsimp only
  let H : M → ℝ := fun q ↦ μ q X
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  obtain ⟨κ, Q, hpκ, h0, _, hκs, hQdiag, hflat, hn', hQsep, hN, hP⟩ :=
    actualMomentHessian_flat_nonDegenerate_even n ψ w μ hm hψ X p hp
  let f : K × N → ℝ := H ∘ (κ.symm : K × N → M)
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H :=
    L.contDiff.contMDiff.comp hm.smooth
  have hz : (0 : K × N) ∈ κ.target := h0 ▸ κ.map_source hpκ
  have hf : ContDiffOn ℝ ∞ f κ.target := (hH.comp_contMDiffOn hκs).contDiffOn
  have hc (b : K) (hb : (b, (0 : N)) ∈ κ.target) : fderiv ℝ f (b, 0) = 0 := by
    let z : K × N := (b, 0)
    have hM := (hflat (κ.symm z) (κ.map_target hb)).mpr (by rw [κ.right_inv hb])
    have hAt := hκs.contMDiffAt (κ.open_target.mem_nhds hb)
    have h' := mfderiv_comp z (hH.mdifferentiableAt (x := κ.symm z) (by simp))
      (hAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h'
    change fderiv ℝ f z =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm z) : E →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ,K × N) 𝓘(ℝ,E) (κ.symm : K × N → M) z : (K × N) →L[ℝ] E) at h'
    have hM' : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H (κ.symm z) : E →L[ℝ] ℝ) = 0 := hM
    rw [hM', ContinuousLinearMap.zero_comp] at h'
    exact h'
  obtain ⟨e, he0, _, _, _, _, _, hq⟩ :=
    smooth_flat_morse_lemma f κ.target κ.open_target hz hf hc hn'
  let g := κ.trans e
  have hpg : p ∈ g.source := by
    change p ∈ (κ.trans e).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hpκ, ?_⟩
    change κ p ∈ e.source
    rwa [h0]
  have heq (q : M) (hmem : q ∈ g.source) : H q - H p = Q (g q).2 := by
    change q ∈ (κ.trans e).source at hmem
    rw [OpenPartialHomeomorph.trans_source] at hmem
    obtain ⟨hqκ,hqe⟩ := hmem
    obtain ⟨_, hvalue⟩ := hq (κ q) hqe
    have hfq : f (κ q) = H q := congrArg H (κ.left_inv hqκ)
    have hfp : f 0 = H p := by rw [← h0]; exact congrArg H (κ.left_inv hpκ)
    rw [hfq, hfp] at hvalue
    exact hvalue.trans (hQdiag (g q).2).symm
  obtain ⟨F,hF⟩ := exists_signed_euclidean_coordinates Q hQsep
  let A := (ContinuousLinearEquiv.refl ℝ K).prodCongr F
  let J := A.toHomeomorph.toOpenPartialHomeomorph
  have hJ : J.source = univ := rfl
  have hgJ : (g.trans J).source = g.source := by
    rw [OpenPartialHomeomorph.trans_source,hJ,preimage_univ,inter_univ]
  refine ⟨sigPos Q,sigNeg Q,g.trans J,hgJ.symm ▸ hpg,?_⟩
  intro q hq
  change H q - H p = ‖(F (g q).2).1‖^2 - ‖(F (g q).2).2‖^2
  rw [← hF]
  exact heq q (hgJ ▸ hq)

/-- Both intrinsic signs are locally constant along any level set of
the actual scalar moment component, with the relative topology. -/
theorem actualMomentComponent_intrinsicSides_localOnLevel (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M),
      let H : M → ℝ := fun q ↦ μ q X
      ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, H q = H p →
        (HasLocalRight H q ↔ HasLocalRight H p) ∧
          (HasLocalLeft H q ↔ HasLocalLeft H p) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p
  dsimp only
  let H : M → ℝ := fun q ↦ μ q X
  by_cases hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p) = 0
  · obtain ⟨a,b,g,hpg,hEq⟩ := actualMomentComponent_critical_open_signed_chart n ψ w μ hm hψ X p hp
    refine ⟨g.source,g.open_source,hpg,?_⟩
    intro q hq hq0
    have hs := signedChart_central_iff_intrinsic g H (H p) hEq hpg rfl
    have ht := signedChart_central_iff_intrinsic g H (H p) hEq hq hq0
    exact ⟨ht.1.trans hs.1.symm,ht.2.trans hs.2.symm⟩
  · let B : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := B.contDiff.contMDiff.comp hm.smooth
    obtain ⟨g,L,v,hpg,_,hv,hEq⟩ := manifoldScalar_open_linear_height H hH p hp
    refine ⟨g.source,g.open_source,hpg,?_⟩
    intro q hq _
    have a := linearChart_intrinsic_both g H (H p) L v hv hEq hpg
    have b := linearChart_intrinsic_both g H (H p) L v hv hEq hq
    exact ⟨iff_of_true b.1 a.1,iff_of_true b.2 a.2⟩

end CannasHarness.Smooth.Ch27MomentHeightSideGerms
