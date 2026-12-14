import CannasHarness.Chapter30ActualKernelTripleBaseDecode

/-!
# Native triple-base cocycle on its exact original domains

This is the stock composition of the two original cross-base overlap
maps. On its true source and target it has the direct formula and
inverse, both smooth there. No direct transition smoothness outside
the triple domain is assumed in these results.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff Manifold

variable {B X E₀ E₁ E₂ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X] [ChartedSpace X B]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  (c₀ c₁ c₂ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁) (f₂ : ∀ p, V p ≃L[ℝ] E₂)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ a₂ : X) {n : ℕ∞ω}
  (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
  (hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
  (hc₂ : c₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
  (hP₀ : ContDiffOn ℝ n (actualProjectionInBaseChart c₀ f₀ Q) c₀.target)
  (hP₁ : ContDiffOn ℝ n (actualProjectionInBaseChart c₁ f₁ Q) c₁.target)
  (hP₂ : ContDiffOn ℝ n (actualProjectionInBaseChart c₂ f₂ Q) c₂.target)
  (hA₀₁ : ContDiffOn ℝ n (fun x => (actualCrossBaseFrameChange c₀ f₀ f₁ x : E₀ →L[ℝ] E₁))
    (actualKernelBaseChange c₀ c₁).source)
  (hA₁₂ : ContDiffOn ℝ n (fun x => (actualCrossBaseFrameChange c₁ f₁ f₂ x : E₁ →L[ℝ] E₂))
    (actualKernelBaseChange c₁ c₂).source)
  (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target) (ha₂ : a₂ ∈ c₂.target)
  (idem : ∀ p ∈ (c₀.source ∪ c₁.source) ∪ c₂.source, Q p * Q p = Q p)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap
  (actualProjectionInBaseChart c₀ f₀ Q a₀)))
local notation "K₂" => (LinearMap.ker (ContinuousLinearMap.toLinearMap
  (actualProjectionInBaseChart c₂ f₂ Q a₂)))
local notation "T₀" => (crossBaseTripleKernelDomain c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂)
local notation "T₂" => (crossBaseTripleKernelDomain c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀)
local notation "e₀₁" => (crossBaseKernelPartialHomeomorph c₀ c₁ f₀ f₁ Q a₀ a₁
  hc₀ hc₁ hP₀ hP₁ hA₀₁ ha₀ ha₁ (fun p hp => idem p (Or.inl hp)))
local notation "e₁₂" => (crossBaseKernelPartialHomeomorph c₁ c₂ f₁ f₂ Q a₁ a₂
  hc₁ hc₂ hP₁ hP₂ hA₁₂ ha₁ ha₂
  (fun p hp => Or.elim hp (fun h => idem p (Or.inl (Or.inr h))) (fun h => idem p (Or.inr h))))
local notation "C₀₂" => (crossBaseKernelProduct c₀ c₂ f₀ f₂ Q a₀ a₂
  (idem _ (Or.inr (OpenPartialHomeomorph.map_target c₂ ha₂))))
local notation "C₂₀" => (crossBaseKernelProduct c₂ c₀ f₂ f₀ Q a₂ a₀
  (idem _ (Or.inl (Or.inl (OpenPartialHomeomorph.map_target c₀ ha₀)))))

noncomputable def nativeTripleBaseKernelComposition :
    OpenPartialHomeomorph (X × K₀) (X × K₂) :=
  (e₀₁).trans e₁₂

local notation "g" => (nativeTripleBaseKernelComposition c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
  hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem)

theorem nativeTripleBaseKernelComposition_domains :
    (g).source = Prod.fst ⁻¹' T₀ ∧ (g).target = Prod.fst ⁻¹' T₂ :=
  ⟨OpenPartialHomeomorph.trans_source e₀₁ e₁₂, OpenPartialHomeomorph.trans_target e₀₁ e₁₂⟩

theorem nativeTripleBaseKernelComposition_direct :
    EqOn g C₀₂ (g).source ∧ EqOn (g).symm C₂₀ (g).target := by
  obtain ⟨hs,ht⟩ := nativeTripleBaseKernelComposition_domains c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem
  constructor
  · intro w hw
    have hw' : w.1 ∈ T₀ := by
      rw [hs] at hw
      exact hw
    exact crossBaseKernelProduct_cocycle c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂ ha₀ ha₁ ha₂ idem w hw'
  · intro w hw
    have hw' : w.1 ∈ T₂ := by
      rw [ht] at hw
      exact hw
    have idem' : ∀ p ∈ (c₂.source ∪ c₁.source) ∪ c₀.source, Q p * Q p = Q p := by
      intro p hp
      rcases hp with (h₂ | h₁) | h₀
      · exact idem p (Or.inr h₂)
      · exact idem p (Or.inl (Or.inr h₁))
      · exact idem p (Or.inl (Or.inl h₀))
    exact crossBaseKernelProduct_cocycle c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀ ha₂ ha₁ ha₀ idem' w hw'

theorem nativeTripleBaseKernelComposition_contDiffOn :
    ContDiffOn ℝ n g (g).source ∧ ContDiffOn ℝ n (g).symm (g).target := by
  have h₀₁ := crossBaseKernelPartialHomeomorph_contDiffOn c₀ c₁ f₀ f₁ Q a₀ a₁
    hc₀ hc₁ hP₀ hP₁ hA₀₁ ha₀ ha₁ (fun p hp => idem p (Or.inl hp))
  have h₁₂ := crossBaseKernelPartialHomeomorph_contDiffOn c₁ c₂ f₁ f₂ Q a₁ a₂
    hc₁ hc₂ hP₁ hP₂ hA₁₂ ha₁ ha₂
    (fun p hp => Or.elim hp (fun h => idem p (Or.inl (Or.inr h))) (fun h => idem p (Or.inr h)))
  have hs : (g).source = (e₀₁).source ∩ e₀₁ ⁻¹' (e₁₂).source :=
    OpenPartialHomeomorph.trans_source e₀₁ e₁₂
  have ht : (g).target = (e₁₂).target ∩ (e₁₂).symm ⁻¹' (e₀₁).target :=
    OpenPartialHomeomorph.trans_target e₀₁ e₁₂
  constructor
  · rw [hs]
    exact h₁₂.1.comp (h₀₁.1.mono inter_subset_left) (fun _ hw => hw.2)
  · rw [ht]
    exact h₀₁.2.comp (h₁₂.2.mono inter_subset_left) (fun _ hw => hw.2)

theorem nativeTripleBaseKernel_direct_contDiffOn :
    ContDiffOn ℝ n C₀₂ (g).source ∧ ContDiffOn ℝ n C₂₀ (g).target := by
  have h := nativeTripleBaseKernelComposition_contDiffOn c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem
  have he := nativeTripleBaseKernelComposition_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem
  exact ⟨h.1.congr (fun _ hw => (he.1 hw).symm), h.2.congr (fun _ hw => (he.2 hw).symm)⟩

/-- When the direct pair is supplied on its full overlap, the true triple
composition agrees with its precise open restriction, not with its
unrestricted source. The direct smoothness input here is only needed
to form that previously defined full direct-pair object. -/
theorem nativeTripleBaseKernelComposition_eqOnSource_restrict
    (hA₀₂ : ContDiffOn ℝ n (fun x => (actualCrossBaseFrameChange c₀ f₀ f₂ x : E₀ →L[ℝ] E₂))
      (actualKernelBaseChange c₀ c₂).source) :
    let e₀₂ := crossBaseKernelPartialHomeomorph c₀ c₂ f₀ f₂ Q a₀ a₂
      hc₀ hc₂ hP₀ hP₂ hA₀₂ ha₀ ha₂
      (fun p hp => Or.elim hp (fun h => idem p (Or.inl (Or.inl h))) (fun h => idem p (Or.inr h)))
    (g).EqOnSource (e₀₂.restrOpen (g).source (g).open_source) := by
  dsimp only
  have hs := (nativeTripleBaseKernelComposition_domains c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
    hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem).1
  constructor
  · rw [OpenPartialHomeomorph.restrOpen_source]
    apply (inter_eq_right.mpr ?_).symm
    intro w hw
    have hw' : w.1 ∈ T₀ := by
      rw [hs] at hw
      exact hw
    exact crossBaseTripleKernelDomain_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂ hw'
  · exact (nativeTripleBaseKernelComposition_direct c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂
      hc₀ hc₁ hc₂ hP₀ hP₁ hP₂ hA₀₁ hA₁₂ ha₀ ha₁ ha₂ idem).1

end Cannas.ActualMovingKernel
