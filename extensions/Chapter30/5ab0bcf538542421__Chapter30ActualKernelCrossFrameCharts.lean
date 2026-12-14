import CannasHarness.Chapter30ActualKernelCrossFrameOperator

/-!
# Actual overlap of the two original fixed-kernel charts in different frames

The overlap is a homeomorphism on the same true base window. Its image
represents the same vector of the same original dependent fibre, not just
a vector in an isomorphic abstract kernel.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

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

local notation "P₀" => (actualProjectionInFrame f₀ Q)
local notation "P₁" => (actualProjectionInFrame f₁ Q)
local notation "W" => (crossFrameWindow f₀ f₁ Q U a₀ a₁)

noncomputable def crossFrameKernelHomeomorph :
    (W × (P₀ a₀).ker) ≃ₜ (W × (P₁ a₁).ker) := by
  let C₀ : W × (P₀ a₀).ker → W × (P₁ a₁).ker := fun w =>
    (w.1, crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) w.1 w.2)
  let C₁ : W × (P₁ a₁).ker → W × (P₀ a₀).ker := fun w =>
    (w.1, crossFrameKernelCoefficient f₁ f₀ Q a₁ a₀ (idem a₀ ha₀) w.1 w.2)
  refine ⟨⟨C₀,C₁,?_,?_⟩,?_,?_⟩
  · intro w
    refine Prod.ext rfl ?_
    exact crossFrameKernelCoefficient_left_inv f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem w.1.2 w.2
  · intro w
    refine Prod.ext rfl ?_
    exact crossFrameKernelCoefficient_left_inv f₁ f₀ Q U a₁ a₀ ha₁ ha₀ idem
      ⟨w.1.2.2,w.1.2.1⟩ w.2
  · let e : W × (P₀ a₀).ker → X × (P₀ a₀).ker := fun w => (w.1.1,w.2)
    have he : Continuous e :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (crossFrameKernelProduct_contDiffOn f₀ f₁ Q U a₀ a₁ hA hP (idem a₁ ha₁)).continuousOn.comp_continuous he (fun w => w.1.2)
    exact continuous_fst.prodMk h.snd
  · let e : W × (P₁ a₁).ker → X × (P₁ a₁).ker := fun w => (w.1.1,w.2)
    have he : Continuous e :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (crossFrameKernelProduct_reverse_contDiffOn f₀ f₁ Q U a₀ a₁ hA hP (idem a₀ ha₀)).continuousOn.comp_continuous he (fun w => w.1.2)
    exact continuous_fst.prodMk h.snd

theorem crossFrameKernelHomeomorph_apply (w : W × (P₀ a₀).ker) :
    crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w =
      (w.1, crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) w.1 w.2) := rfl

theorem crossFrameKernelHomeomorph_symm_apply (w : W × (P₁ a₁).ker) :
    (crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem).symm w =
      (w.1, crossFrameKernelCoefficient f₁ f₀ Q a₁ a₀ (idem a₀ ha₀) w.1 w.2) := rfl

/-- Comparing the literal outputs of the two previously defined kernel
charts. The second chart gives exactly the changed ambient coordinates. -/
theorem crossFrameKernelCharts_ambient_agree (w : W × (P₀ a₀).ker) :
    let z := crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w
    let c₀ := kernelChart P₀ U a₀ hP ha₀
      (fun x hx => actualProjectionInFrame_idempotent f₀ Q x (idem x hx))
    let c₁ := kernelChart P₁ U a₁ (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP) ha₁
      (fun x hx => actualProjectionInFrame_idempotent f₁ Q x (idem x hx))
    (c₁ (⟨w.1.1,w.1.2.2⟩, z.2)).1.2 =
      actualAmbientFrameChange f₀ f₁ w.1.1 (c₀ (⟨w.1.1,w.1.2.1⟩,w.2)).1.2 := by
  dsimp only
  rw [kernelChart_apply, kernelChart_apply]
  change kernelTransport P₁ a₁ w.1
      (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) w.1 w.2 : E₁) =
    actualAmbientFrameChange f₀ f₁ w.1.1 (kernelTransport P₀ a₀ w.1 w.2)
  rw [crossFrameKernelCoefficient_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem w.1.2 w.2,
    operator_apply_inverse_apply (kernelTransport P₁ a₁ w.1) w.1.2.2.2]

/-- Hence both actual charts represent literally the same vector in the
original dependent ambient fibre over the original base point. -/
theorem crossFrameKernelCharts_intrinsic_agree (w : W × (P₀ a₀).ker) :
    let z := crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w
    let c₀ := kernelChart P₀ U a₀ hP ha₀
      (fun x hx => actualProjectionInFrame_idempotent f₀ Q x (idem x hx))
    let c₁ := kernelChart P₁ U a₁ (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP) ha₁
      (fun x hx => actualProjectionInFrame_idempotent f₁ Q x (idem x hx))
    (f₁ w.1.1).symm (c₁ (⟨w.1.1,w.1.2.2⟩, z.2)).1.2 =
      (f₀ w.1.1).symm (c₀ (⟨w.1.1,w.1.2.1⟩, w.2)).1.2 := by
  have h := crossFrameKernelCharts_ambient_agree f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w
  dsimp only at h ⊢
  rw [h, actualAmbientFrameChange_apply f₀ f₁]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

end Cannas.ActualMovingKernel
