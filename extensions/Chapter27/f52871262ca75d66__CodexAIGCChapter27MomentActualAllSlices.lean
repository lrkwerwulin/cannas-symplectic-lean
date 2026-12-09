import CannasHarness.CodexAIGCChapter27MomentNativeIndex
import CannasHarness.CodexAIGCChapter27MomentFlatCombined
import CannasHarness.CodexAIGCChapter27NormalInertiaCongruence
import CannasHarness.CodexAIGCChapter27LocalChartDerivativeEquiv

import CannasHarness.CodexAIGCChapter27SmoothFlatMorse
import CannasHarness.CodexAIGCChapter27EvenQuadraticChart

noncomputable section

open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentActualAllSlices

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27MomentComponentChartFundamental
open Ch27MomentNativeIndex Ch27MomentFlatCombined Ch27NativeRangeHessian
open Ch27LocalChartHessian Ch27LocalChartDerivativeEquiv Ch27SmoothFlatMorse
open CannasHarness.Chapter27NormalInertiaCongruence

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private def asAlgebraic (B : E →L[ℝ] E →L[ℝ] ℝ) :
    E →ₗ[ℝ] Module.Dual ℝ E :=
  LinearMap.mk₂ ℝ (fun (u v : E) ↦ B u v)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- Flatten the genuine critical set and keep the normal Hessian's nondegeneracy
and intrinsic parity in the very same chart. -/
theorem actualMomentHessian_flat_nonDegenerate_even (n : ℕ) :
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
      ∃ (κ : OpenPartialHomeomorph M (K × N)) (Q : QuadraticForm ℝ N),
        p ∈ κ.source ∧ κ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) ∞ (κ : M → K × N) κ.source ∧
        ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) ∞ (κ.symm : K × N → M) κ.target ∧
        (∀ z : N, Q z = (1/2 : ℝ) *
          (fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0 (0,z) (0,z))) ∧
        (∀ q ∈ κ.source, (show E →L[ℝ] ℝ from
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H q) = 0 ↔ (κ q).2 = 0) ∧
        (∀ u : N, (∀ v : N,
          fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0 (0,u) (0,v) = 0) → u = 0) ∧
        (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft ∧
        Even (sigNeg Q) ∧ Even (sigPos Q) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p hp
  let H : M → ℝ := fun q ↦ μ q X
  let D := fderiv ℝ (fundamentalInChart ψ X p) ((chartAt E p) p)
  let K := D.ker
  let N := D.toLinearMap.range
  let B := fderiv ℝ (fderiv ℝ (componentInChart μ X p)) ((chartAt E p) p)
  obtain ⟨hKN,κ,hpκ,h0,hκ,hκs,hflat,hCker,_,hnondeg⟩ :=
    actualMomentCriticalLocus_flatChart_normalHessian n ψ w μ hm hψ X p hp
  let C := fderiv ℝ (fderiv ℝ (H ∘ (κ.symm : K × N → M))) 0
  obtain ⟨A,hA,_⟩ := actualChartTransition_derivativeEquiv p κ hpκ hκ hκs
  obtain ⟨hBK,hSym,_,_⟩ := actualMomentHessian_generatorRange_nondegenerate n ψ w μ hm hψ X p hp
  have hCB (u v : K × N) : C u v = B (A u) (A v) := by
    have h := actualMomentHessian_in_local_chart n ψ w μ hm X p hp κ hpκ hκs u v
    dsimp only at h hA
    rw [h0] at hA
    rw [h0, ← hA] at h
    exact h
  let F : N →ₗ[ℝ] E := A.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ K N)
  have hf (u : N) (hu : F u ∈ K) : u = 0 := by
    have hBu : B (A (0,u)) = 0 := by
      have hmem : A (0,u) ∈ B.ker := hBK.symm ▸ hu
      exact hmem
    have hc : C (0,u) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [hCB,hBu]
      rfl
    have hl : ((0,u) : K × N) ∈ (LinearMap.inl ℝ K N).range := hCker ▸ hc
    obtain ⟨b,hb⟩ := hl
    exact (congrArg Prod.snd hb).symm
  have hRad : K ≤ (asAlgebraic B).ker := by
    intro u hu
    have hmem : u ∈ B.ker := hBK.symm ▸ hu
    have h0' : B u = 0 := hmem
    apply LinearMap.ext
    intro v
    exact DFunLike.congr_fun h0' v
  let Q₀ := pullQuadratic (asAlgebraic B) F
  let Q : QuadraticForm ℝ N := (1/2 : ℝ) • Q₀
  have he : QuadraticMap.Equivalent Q₀ (normalQuadratic N B) :=
    equivalent_along_radical (asAlgebraic B) K N hKN hRad hSym F hf
  have hscale := equivalent_pos_smul Q₀ (s := (1/2 : ℝ)) (by norm_num)
  have hn := actualMomentHessian_native_index_coindex_even n ψ w μ hm hψ X p hp
  have hQdiag (z : N) : Q z = (1/2 : ℝ) * C (0,z) (0,z) := by
    change (1/2 : ℝ) * B (A (0,z)) (A (0,z)) = (1/2 : ℝ) * C (0,z) (0,z)
    rw [hCB]
  have hn' (u : N) (hu : ∀ v : N, C (0, u) (0, v) = 0) : u = 0 := by
    let R := (LinearMap.inr ℝ K N).range
    let U : R := ⟨(0, u), ⟨u, rfl⟩⟩
    have hU : ∀ V : R, C (U : K × N) (V : K × N) = 0 := by
      rintro ⟨v, hv⟩
      obtain ⟨w, rfl⟩ := hv
      exact hu w
    have he := hnondeg U hU
    exact congrArg (fun x : R => (x : K × N).2) he
  let Aform : LinearMap.BilinForm ℝ N := ((1/2 : ℝ) • asAlgebraic B).compl₁₂ F F
  have hAform (u v : N) : Aform u v = (1/2 : ℝ) * C (0,u) (0,v) := by
    change (1/2 : ℝ) * B (A (0,u)) (A (0,v)) = (1/2 : ℝ) * C (0,u) (0,v)
    rw [hCB]
  have hAsym (u v : N) : Aform u v = Aform v u := by
    change (1/2 : ℝ) * B (A (0,u)) (A (0,v)) = (1/2 : ℝ) * B (A (0,v)) (A (0,u))
    rw [hSym]
  have hQform : Q = Aform.toQuadraticMap := by
    ext z
    exact (hQdiag z).trans (hAform z z).symm
  have hQsep : (QuadraticMap.associated (R := ℝ) Q).SeparatingLeft := by
    rw [hQform, QuadraticMap.associated_left_inverse ℝ hAsym]
    intro u hu
    apply hn' u
    intro v
    have hh := hu v
    rw [hAform] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  refine ⟨κ,Q,hpκ,h0,hκ,hκs,hQdiag,hflat,hn',hQsep,?_⟩
  change Even (sigNeg ((1/2 : ℝ) • Q₀)) ∧ Even (sigPos ((1/2 : ℝ) • Q₀))
  rw [hscale.sigNeg_eq,hscale.sigPos_eq,he.sigNeg_eq,he.sigPos_eq]
  exact hn


attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

/-- At an actual critical point of a torus moment component, arbitrarily small
open neighborhoods meet each supported level in a path-connected set. -/
theorem actualMomentComponent_open_pathConnected_slices (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w)
      (X : TorusVector n) (p : M)
      (_hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (W : Set M), IsOpen W → p ∈ W →
        ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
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
  apply CannasHarness.Chapter27EvenQuadraticChart.evenQuadraticChart_exists_open_pathConnected_slices
    g p hpg hg0 H Q ?_ hQsep hP hN W hW hpW
  intro q hmem
  change q ∈ (κ.trans e).source at hmem
  rw [OpenPartialHomeomorph.trans_source] at hmem
  obtain ⟨hqκ,hqe⟩ := hmem
  obtain ⟨_, hvalue⟩ := hq (κ q) hqe
  have hfq : f (κ q) = H q := congrArg H (κ.left_inv hqκ)
  have hfp : f 0 = H p := by rw [← h0]; exact congrArg H (κ.left_inv hpκ)
  rw [hfq, hfp] at hvalue
  exact hvalue.trans (hQdiag (g q).2).symm

end CannasHarness.Smooth.Ch27MomentActualAllSlices
