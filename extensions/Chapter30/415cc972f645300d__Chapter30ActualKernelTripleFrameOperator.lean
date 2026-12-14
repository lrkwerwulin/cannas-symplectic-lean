import CannasHarness.Chapter30ActualKernelCrossFrameOperator

/-!
# Three actual ambient frames of one moving kernel

The base domain is the simultaneous intersection of the three original
invertibility windows. Each transition is the existing coefficient on
the corresponding pair of genuine windows of the same intrinsic field.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

variable {X E₀ E₁ E₂ : Type*} {V : X → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (f₂ : ∀ x, V x ≃L[ℝ] E₂)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ a₂ : X)

local notation "P₀" => (actualProjectionInFrame f₀ Q)
local notation "P₁" => (actualProjectionInFrame f₁ Q)
local notation "P₂" => (actualProjectionInFrame f₂ Q)
local notation "A₀₁" => (actualAmbientFrameChange f₀ f₁)
local notation "A₁₂" => (actualAmbientFrameChange f₁ f₂)
local notation "A₀₂" => (actualAmbientFrameChange f₀ f₂)

/-- The ambient changes are compositions through the very same V(x). -/
theorem actualAmbientFrameChange_chain_apply (x : X) (v : E₀) :
    A₁₂ x (A₀₁ x v) = A₀₂ x v := by
  change f₂ x ((f₁ x).symm (f₁ x ((f₀ x).symm v))) = f₂ x ((f₀ x).symm v)
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actualAmbientFrameChange_chain (x : X) :
    (A₁₂ x : E₁ →L[ℝ] E₂).comp (A₀₁ x : E₀ →L[ℝ] E₁) =
      (A₀₂ x : E₀ →L[ℝ] E₂) :=
  ContinuousLinearMap.ext (actualAmbientFrameChange_chain_apply f₀ f₁ f₂ x)

def crossFrameTripleWindow : Set X :=
  crossFrameWindow f₀ f₁ Q U a₀ a₁ ∩ kernelWindow P₂ U a₂

local notation "T" => (crossFrameTripleWindow f₀ f₁ f₂ Q U a₀ a₁ a₂)

theorem crossFrameTripleWindow_pairs :
    T ⊆ crossFrameWindow f₀ f₁ Q U a₀ a₁ ∧
      T ⊆ crossFrameWindow f₁ f₂ Q U a₁ a₂ ∧
      T ⊆ crossFrameWindow f₀ f₂ Q U a₀ a₂ :=
  ⟨fun _ hx => hx.1, fun _ hx => ⟨hx.1.2,hx.2⟩, fun _ hx => ⟨hx.1.1,hx.2⟩⟩

/-- Composition of the literal continuous linear fibre maps, not of
unconstrained operators on the ambient spaces. -/
theorem crossFrameKernelCoefficient_cocycle (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U)
    (ha₂ : a₂ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x) {x : X} (hx : x ∈ T) :
    (crossFrameKernelCoefficient f₁ f₂ Q a₁ a₂ (idem a₂ ha₂) x).comp
      (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x) =
    crossFrameKernelCoefficient f₀ f₂ Q a₀ a₂ (idem a₂ ha₂) x := by
  have hx₀₁ : x ∈ crossFrameWindow f₀ f₁ Q U a₀ a₁ := hx.1
  have hx₁₂ : x ∈ crossFrameWindow f₁ f₂ Q U a₁ a₂ := ⟨hx.1.2,hx.2⟩
  have hx₀₂ : x ∈ crossFrameWindow f₀ f₂ Q U a₀ a₂ := ⟨hx.1.1,hx.2⟩
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change (crossFrameKernelCoefficient f₁ f₂ Q a₁ a₂ (idem a₂ ha₂) x
      (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x v) : E₂) =
    (crossFrameKernelCoefficient f₀ f₂ Q a₀ a₂ (idem a₂ ha₂) x v : E₂)
  rw [crossFrameKernelCoefficient_value f₁ f₂ Q U a₁ a₂ ha₁ ha₂ idem hx₁₂,
    crossFrameKernelCoefficient_value f₀ f₂ Q U a₀ a₂ ha₀ ha₂ idem hx₀₂,
    crossFrameKernelCoefficient_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem hx₀₁,
    operator_apply_inverse_apply (kernelTransport P₁ a₁ x) hx.1.2.2,
    actualAmbientFrameChange_chain_apply f₀ f₁ f₂]

theorem crossFrameKernelProduct_cocycle (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U)
    (ha₂ : a₂ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x)
    (w : X × (P₀ a₀).ker) (hw : w.1 ∈ T) :
    crossFrameKernelProduct f₁ f₂ Q a₁ a₂ (idem a₂ ha₂)
      (crossFrameKernelProduct f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) w) =
    crossFrameKernelProduct f₀ f₂ Q a₀ a₂ (idem a₂ ha₂) w := by
  refine Prod.ext rfl ?_
  exact DFunLike.congr_fun
    (crossFrameKernelCoefficient_cocycle f₀ f₁ f₂ Q U a₀ a₁ a₂ ha₀ ha₁ ha₂ idem hw) w.2

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace E₀] [CompleteSpace E₁] [CompleteSpace E₂]

omit [CompleteSpace E₀] [CompleteSpace E₁] [CompleteSpace E₂] in
theorem actualAmbientFrameChange_chain_contDiffOn {n : ℕ∞ω}
    (hA₀₁ : ContDiffOn ℝ n (fun x => (A₀₁ x : E₀ →L[ℝ] E₁)) U)
    (hA₁₂ : ContDiffOn ℝ n (fun x => (A₁₂ x : E₁ →L[ℝ] E₂)) U) :
    ContDiffOn ℝ n (fun x => (A₀₂ x : E₀ →L[ℝ] E₂)) U :=
  (hA₁₂.clm_comp hA₀₁).congr (fun x _ => (actualAmbientFrameChange_chain f₀ f₁ f₂ x).symm)

theorem crossFrameTripleWindow_isOpen {n : ℕ∞ω}
    (hA₀₁ : ContDiffOn ℝ n (fun x => (A₀₁ x : E₀ →L[ℝ] E₁)) U)
    (hA₁₂ : ContDiffOn ℝ n (fun x => (A₁₂ x : E₁ →L[ℝ] E₂)) U)
    (hP₀ : ContDiffOn ℝ n P₀ U) (hU : IsOpen U) :
    IsOpen T := by
  have hP₂ := actualProjectionSecondFrame_contDiffOn f₀ f₂ Q
    (actualAmbientFrameChange_chain_contDiffOn f₀ f₁ f₂ U hA₀₁ hA₁₂) hP₀
  exact (crossFrameWindow_isOpen f₀ f₁ Q U a₀ a₁ hA₀₁ hP₀ hU).inter
    (kernelWindow_isOpen P₂ U a₂ hU (kernelTransport_contDiffOn P₂ U a₂ hP₂).continuousOn)

end Smooth

end Cannas.ActualMovingKernel
