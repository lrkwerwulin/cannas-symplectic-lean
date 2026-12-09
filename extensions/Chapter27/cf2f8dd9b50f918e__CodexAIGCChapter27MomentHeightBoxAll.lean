import CannasHarness.CodexAIGCChapter27MomentLocalHeightSection
import CannasHarness.CodexAIGCChapter27MomentRegularHeightSection

noncomputable section

open Set
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27MomentHeightBoxAll

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentLocalHeightSection Ch27MomentRegularHeightSection
open CannasHarness.Chapter27SignedHeightInterval

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

private theorem signedHeightInterval_two_sided (c d : ℝ) (hd : 0 < d) :
    (fun t : ℝ ↦ c + t) '' signedHeightInterval True True (Real.sqrt d) =
      Ioo (c - d) (c + d) := by
  have hh : signedHeightInterval True True (Real.sqrt d) = Ioo (-d) d := by
    ext t
    simp [signedHeightInterval, Real.sq_sqrt hd.le]
  rw [hh]
  ext h
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro hh
    exact ⟨h-c,⟨by linarith [hh.1],by linarith [hh.2]⟩,by ring⟩

/-- Uniform box interface for each point of a genuine scalar moment
component, including regular, saddle, definite and constant local cases.
This is a pointwise local result, not a quotient-space assertion. -/
theorem actualMomentComponent_every_point_has_height_box (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n) (p : M),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (W : Set M), IsOpen W → p ∈ W →
        ∃ (U : Set M) (r : ℝ) (pos neg : Prop),
          0 < r ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsPathConnected U ∧
          H '' U = (fun t : ℝ ↦ H p + t) '' signedHeightInterval pos neg r ∧
          (∃ σ : ℝ → M, ContinuousOn σ (H '' U) ∧ σ (H p) = p ∧
            ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
          ∀ h : ℝ, {x ∈ U | H x = h}.Nonempty → IsPathConnected {x ∈ U | H x = h} := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p
  dsimp only
  intro W hW hpW
  let H : M → ℝ := fun q ↦ μ q X
  by_cases hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p) = 0
  · obtain ⟨U,r,nPos,nNeg,_,_,hr,ho,hpU,hUW,hpc,himage,hsec,hslices⟩ :=
      actualMomentComponent_open_local_height_section n ψ w μ hm hψ X p hp W hW hpW
    exact ⟨U,r,0<nPos,0<nNeg,hr,ho,hpU,hUW,hpc,himage,hsec,hslices⟩
  · obtain ⟨U,d,hd,ho,hpU,hUW,hpc,himage,hsec,hslices⟩ :=
      actualMomentComponent_regular_open_local_height_section n ψ w μ hm X p hp W hW hpW
    refine ⟨U,Real.sqrt d,True,True,Real.sqrt_pos.2 hd,ho,hpU,hUW,hpc,?_,hsec,hslices⟩
    exact himage.trans (signedHeightInterval_two_sided (H p) d hd).symm

end CannasHarness.Smooth.Ch27MomentHeightBoxAll
