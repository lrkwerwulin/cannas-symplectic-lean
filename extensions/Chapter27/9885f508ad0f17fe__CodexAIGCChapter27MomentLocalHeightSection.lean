import CannasHarness.CodexAIGCChapter27MomentActualAllSlices
import CannasHarness.CodexAIGCChapter27EvenQuadraticSection

noncomputable section

open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentLocalHeightSection

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentActualAllSlices Ch27SmoothFlatMorse
open CannasHarness.Chapter27EvenQuadraticSection CannasHarness.Chapter27SignedHeightInterval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

/-- At a genuine moment-critical point the same arbitrarily small open patch
has exact interval height image, a continuous section through the point, and
path-connected nonempty height slices. The two signs are given by the intrinsic
indices of the half-Hessian of the chart used in the construction. -/
theorem actualMomentComponent_open_local_height_section (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (W : Set M), IsOpen W → p ∈ W →
        ∃ (U : Set M) (r : ℝ) (nPos nNeg : ℕ), Even nPos ∧ Even nNeg ∧
          0 < r ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsPathConnected U ∧
          H '' U = (fun t : ℝ ↦ H p + t) '' signedHeightInterval (0 < nPos) (0 < nNeg) r ∧
          (∃ σ : ℝ → M, ContinuousOn σ (H '' U) ∧ σ (H p) = p ∧
            ∀ h ∈ H '' U, σ h ∈ U ∧ H (σ h) = h) ∧
          ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  dsimp only
  intro W hW hpW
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
  obtain ⟨e, he0, he00, _, _, _, _, hq⟩ :=
    smooth_flat_morse_lemma f κ.target κ.open_target hz hf hc hn'
  let g := κ.trans e
  have hpg : p ∈ g.source := by
    change p ∈ (κ.trans e).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hpκ, ?_⟩
    change κ p ∈ e.source
    rwa [h0]
  have hg0 : g p = 0 := by
    change e (κ p) = 0
    rw [h0, he00]
  have heq (q : M) (hmem : q ∈ g.source) : H q - H p = Q (g q).2 := by
    change q ∈ (κ.trans e).source at hmem
    rw [OpenPartialHomeomorph.trans_source] at hmem
    obtain ⟨hqκ,hqe⟩ := hmem
    obtain ⟨_, hvalue⟩ := hq (κ q) hqe
    have hfq : f (κ q) = H q := congrArg H (κ.left_inv hqκ)
    have hfp : f 0 = H p := by rw [← h0]; exact congrArg H (κ.left_inv hpκ)
    rw [hfq, hfp] at hvalue
    exact hvalue.trans (hQdiag (g q).2).symm
  obtain ⟨U,r,hr,ho,hpU,hUW,hpc,himage,hsection,hslices⟩ :=
    evenQuadraticChart_exists_open_section_and_slices g p hpg hg0 H Q heq hQsep hP hN W hW hpW
  exact ⟨U,r,sigPos Q,sigNeg Q,hP,hN,hr,ho,hpU,hUW,hpc,himage,hsection,hslices⟩

end CannasHarness.Smooth.Ch27MomentLocalHeightSection
