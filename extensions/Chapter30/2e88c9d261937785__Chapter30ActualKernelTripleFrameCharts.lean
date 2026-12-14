import CannasHarness.Chapter30ActualKernelCrossFrameCharts
import CannasHarness.Chapter30ActualKernelTripleFrameOperator

/-!
# Triple compatibility of the actual cross-frame kernel overlap charts

Each arrow really is the restriction of the prior homeomorphism on the
pairwise overlap. No unrelated abstract linear identifications are used.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

section Restrict

variable {X E₀ E₁ : Type*} {V : X → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ : X)
  {n : ℕ∞ω}
  (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
  (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U)
  (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₀ Q a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₁ Q a₁)))
local notation "W" => (crossFrameWindow f₀ f₁ Q U a₀ a₁)

noncomputable def crossFrameKernelHomeomorphWithin (T : Set X) (hT : T ⊆ W) :
    (T × K₀) ≃ₜ (T × K₁) := by
  let e := crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem
  let i : T → W := fun x => ⟨x.1,hT x.2⟩
  let i₀ : T × K₀ → W × K₀ := fun w => (i w.1,w.2)
  let i₁ : T × K₁ → W × K₁ := fun w => (i w.1,w.2)
  have hc : Continuous i := continuous_subtype_val.subtype_mk (fun x : T => hT x.2)
  refine ⟨⟨(fun w => (w.1,(e (i₀ w)).2)), (fun w => (w.1,(e.symm (i₁ w)).2)),
    ?_,?_⟩, ?_,?_⟩
  · intro w
    have hw : i₁ (w.1,(e (i₀ w)).2) = e (i₀ w) := rfl
    calc
      _ = (w.1,(i₀ w).2) := by
        change (w.1,(e.symm (i₁ (w.1,(e (i₀ w)).2))).2) = _
        rw [hw, e.symm_apply_apply]
      _ = w := rfl
  · intro w
    have hw : i₀ (w.1,(e.symm (i₁ w)).2) = e.symm (i₁ w) := rfl
    calc
      _ = (w.1,(i₁ w).2) := by
        change (w.1,(e (i₀ (w.1,(e.symm (i₁ w)).2))).2) = _
        rw [hw, e.apply_symm_apply]
      _ = w := rfl
  · exact continuous_fst.prodMk (e.continuous.comp
      ((hc.comp continuous_fst).prodMk continuous_snd)).snd
  · exact continuous_fst.prodMk (e.symm.continuous.comp
      ((hc.comp continuous_fst).prodMk continuous_snd)).snd

theorem crossFrameKernelHomeomorphWithin_apply (T : Set X) (hT : T ⊆ W)
    (w : T × K₀) :
    crossFrameKernelHomeomorphWithin f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem T hT w =
      (w.1, (crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem
        (⟨w.1.1,hT w.1.2⟩,w.2)).2) := rfl

theorem crossFrameKernelHomeomorphWithin_symm_apply (T : Set X) (hT : T ⊆ W)
    (w : T × K₁) :
    (crossFrameKernelHomeomorphWithin f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem T hT).symm w =
      (w.1, ((crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem).symm
        (⟨w.1.1,hT w.1.2⟩,w.2)).2) := rfl

end Restrict

section Triple

variable {X E₀ E₁ E₂ : Type*} {V : X → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (f₂ : ∀ x, V x ≃L[ℝ] E₂)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ a₂ : X)
  {n : ℕ∞ω}
  (hA₀₁ : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
  (hA₁₂ : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₁ f₂ x : E₁ →L[ℝ] E₂)) U)
  (hP₀ : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U)
  (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U) (ha₂ : a₂ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x)

local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₀ Q a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₁ Q a₁)))
local notation "K₂" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (actualProjectionInFrame f₂ Q a₂)))
local notation "T" => (crossFrameTripleWindow f₀ f₁ f₂ Q U a₀ a₁ a₂)
local notation "pairs" => (crossFrameTripleWindow_pairs f₀ f₁ f₂ Q U a₀ a₁ a₂)

/-- The composition equality is in actual homeomorphisms on the common
base subset, not merely an equality after forgetting membership. -/
theorem crossFrameKernelHomeomorph_cocycle :
    let e₀₁ : (T × K₀) ≃ₜ (T × K₁) :=
      crossFrameKernelHomeomorphWithin f₀ f₁ Q U a₀ a₁ hA₀₁ hP₀ ha₀ ha₁ idem T pairs.1
    let e₁₂ : (T × K₁) ≃ₜ (T × K₂) :=
      crossFrameKernelHomeomorphWithin f₁ f₂ Q U a₁ a₂ hA₁₂
        (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA₀₁ hP₀) ha₁ ha₂ idem T pairs.2.1
    let e₀₂ : (T × K₀) ≃ₜ (T × K₂) :=
      crossFrameKernelHomeomorphWithin f₀ f₂ Q U a₀ a₂
        (actualAmbientFrameChange_chain_contDiffOn f₀ f₁ f₂ U hA₀₁ hA₁₂)
        hP₀ ha₀ ha₂ idem T pairs.2.2
    e₀₁.trans e₁₂ = e₀₂ := by
  dsimp only
  apply Homeomorph.ext
  intro w
  refine Prod.ext rfl ?_
  exact DFunLike.congr_fun
    (crossFrameKernelCoefficient_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ ha₀ ha₁ ha₂ idem w.1.2) w.2

end Triple

end Cannas.ActualMovingKernel
