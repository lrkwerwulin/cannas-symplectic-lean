import CannasHarness.CodexAIGCChapter27MomentFlatCombined
import CannasHarness.CodexAIGCChapter27SmoothFlatMorse

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentSmoothQuadratic
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartFundamental Ch27MomentComponentChartHessian Ch27MomentFlatCombined Ch27SmoothFlatMorse

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Quadratic coordinates for the genuine moment component. The quadratic
form is one half of the chart Hessian restricted to the normal factor. -/
theorem actualMomentComponent_smoothQuadraticCoordinates (n : ℕ) :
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
      ∃ κ : OpenPartialHomeomorph M (K × N), ∃ e : OpenPartialHomeomorph (K × N) (K × N),
        p ∈ κ.source ∧ κ p = 0 ∧ (0 : K × N) ∈ e.source ∧ e 0 = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ.trans e : M → K × N) (κ.trans e).source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ ((κ.trans e).symm : K × N → M) (κ.trans e).target ∧
        HasFDerivAt e (ContinuousLinearMap.id ℝ (K × N)) 0 ∧
        ∀ q ∈ (κ.trans e).source, ((κ.trans e) q).1 = (κ q).1 ∧
          H q - H p = (1 / 2 : ℝ) * (fderiv ℝ
            (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
            (0, ((κ.trans e) q).2) (0, ((κ.trans e) q).2)) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  dsimp only
  let H : M → ℝ := fun q ↦ μ q X
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  obtain ⟨_, κ, hpκ, h0, hκ, hκs, hflat, _, _, hn⟩ :=
    actualMomentCriticalLocus_flatChart_normalHessian n ψ w μ hm hψ X p hp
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
  have hn' (u : N) (hu : ∀ v : N, fderiv ℝ (fderiv ℝ f) 0 (0, u) (0, v) = 0) : u = 0 := by
    let R := (LinearMap.inr ℝ K N).range
    let U : R := ⟨(0, u), ⟨u, rfl⟩⟩
    have hU : ∀ V : R, fderiv ℝ (fderiv ℝ f) 0 (U : K × N) (V : K × N) = 0 := by
      rintro ⟨v, hv⟩
      obtain ⟨w, rfl⟩ := hv
      exact hu w
    have he := hn U hU
    exact congrArg (fun x : R => (x : K × N).2) he
  obtain ⟨e, he0, he00, _, he, he', hfd, hq⟩ :=
    smooth_flat_morse_lemma f κ.target κ.open_target hz hf hc hn'
  have hforward : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞
      (κ.trans e : M → K × N) (κ.trans e).source :=
    he.contMDiffOn.comp (hκ.mono (by rw [OpenPartialHomeomorph.trans_source]; exact Set.inter_subset_left))
      (by rw [OpenPartialHomeomorph.trans_source]; exact fun _ hq ↦ hq.2)
  have hreverse : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞
      ((κ.trans e).symm : K × N → M) (κ.trans e).target :=
    hκs.comp (he'.contMDiffOn.mono (by rw [OpenPartialHomeomorph.trans_target]; exact Set.inter_subset_left))
      (by rw [OpenPartialHomeomorph.trans_target]; exact fun _ hq ↦ hq.2)
  refine ⟨κ, e, hpκ, h0, he0, he00, hκ, hκs, hforward, hreverse, hfd, ?_⟩
  intro q hmem
  rw [OpenPartialHomeomorph.trans_source] at hmem
  obtain ⟨hqκ, hqe⟩ := hmem
  obtain ⟨hbase, hvalue⟩ := hq (κ q) hqe
  have hfq : f (κ q) = H q := congrArg H (κ.left_inv hqκ)
  have hfp : f 0 = H p := by rw [← h0]; exact congrArg H (κ.left_inv hpκ)
  rw [hfq, hfp] at hvalue
  exact ⟨hbase, hvalue⟩

end CannasHarness.Smooth.Ch27MomentSmoothQuadratic
