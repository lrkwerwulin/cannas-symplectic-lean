import CannasHarness.Chapter30ActualAmbientKernelFrameData

/-!
# Operators between the actual fixed kernel models of two ambient frames

The genuine change on the unit overlap is S₁(x) inverse, then A(x),
then S₀(x) in operator-composition order. Both frames act on the same
intrinsic ambient fibre; no hypothetical intertwining is supplied.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped Ring ContDiff

variable {X E₀ E₁ : Type*} {V : X → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ : X)

local notation "P₀" => (actualProjectionInFrame f₀ Q)
local notation "P₁" => (actualProjectionInFrame f₁ Q)
local notation "S₀" => (kernelTransport P₀ a₀)
local notation "S₁" => (kernelTransport P₁ a₁)

def crossFrameWindow : Set X :=
  kernelWindow P₀ U a₀ ∩ kernelWindow P₁ U a₁

/-- The fixed target projection only totalizes the coefficient. Its action
on the actual image on the overlap is proved to be the identity. -/
noncomputable def crossFrameKernelCoefficient (h₁ : Q a₁ * Q a₁ = Q a₁) (x : X) :
    (P₀ a₀).ker →L[ℝ] (P₁ a₁).ker :=
  (kernelCodomainProjection (P₁ a₁) (actualProjectionInFrame_idempotent f₁ Q a₁ h₁)).comp
    (((S₁ x)⁻¹ʳ).comp
      (((actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁).comp (S₀ x)).comp
        (P₀ a₀).ker.subtypeL))

theorem crossFrameKernelCoefficient_value (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U)
    (idem : ∀ x ∈ U, Q x * Q x = Q x) {x : X}
    (hx : x ∈ crossFrameWindow f₀ f₁ Q U a₀ a₁) (v : (P₀ a₀).ker) :
    (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x v : E₁) =
      (S₁ x)⁻¹ʳ (actualAmbientFrameChange f₀ f₁ x (S₀ x v)) := by
  have h0 := actualProjectionInFrame_idempotent f₀ Q x (idem x hx.1.1)
  have h1 := actualProjectionInFrame_idempotent f₁ Q x (idem x hx.2.1)
  have ha0 := actualProjectionInFrame_idempotent f₀ Q a₀ (idem a₀ ha₀)
  have ha1 := actualProjectionInFrame_idempotent f₁ Q a₁ (idem a₁ ha₁)
  have hv : P₀ x (S₀ x v) = 0 :=
    projectionTransport_maps_kernel (P₀ x) (P₀ a₀) h0 ha0 v v.2
  have hA : P₁ x (actualAmbientFrameChange f₀ f₁ x (S₀ x v)) = 0 := by
    rw [actualProjectionInFrames_intertwine f₀ f₁ Q x, hv, map_zero]
  have hk : P₁ a₁ ((S₁ x)⁻¹ʳ (actualAmbientFrameChange f₀ f₁ x (S₀ x v))) = 0 :=
    projectionTransport_inverse_maps_kernel (P₁ x) (P₁ a₁) h1 ha1 hx.2.2 _ hA
  exact kernelCodomainProjection_eq_of_mem (P₁ a₁) ha1 _ hk

/-- The literal reverse uses the inverse of the actual ambient change. -/
theorem crossFrameKernelCoefficient_reverse_value (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U)
    (idem : ∀ x ∈ U, Q x * Q x = Q x) {x : X}
    (hx : x ∈ crossFrameWindow f₀ f₁ Q U a₀ a₁) (v : (P₁ a₁).ker) :
    (crossFrameKernelCoefficient f₁ f₀ Q a₁ a₀ (idem a₀ ha₀) x v : E₀) =
      (S₀ x)⁻¹ʳ ((actualAmbientFrameChange f₀ f₁ x).symm (S₁ x v)) := by
  rw [crossFrameKernelCoefficient_value f₁ f₀ Q U a₁ a₀ ha₁ ha₀ idem ⟨hx.2,hx.1⟩ v,
    actualAmbientFrameChange_reverse f₀ f₁ x]

theorem crossFrameKernelCoefficient_left_inv (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U)
    (idem : ∀ x ∈ U, Q x * Q x = Q x) {x : X}
    (hx : x ∈ crossFrameWindow f₀ f₁ Q U a₀ a₁) (v : (P₀ a₀).ker) :
    crossFrameKernelCoefficient f₁ f₀ Q a₁ a₀ (idem a₀ ha₀) x
      (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x v) = v := by
  apply Subtype.ext
  rw [crossFrameKernelCoefficient_reverse_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem hx,
    crossFrameKernelCoefficient_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem hx]
  rw [operator_apply_inverse_apply (S₁ x) hx.2.2, ContinuousLinearEquiv.symm_apply_apply,
    operator_inverse_apply_apply (S₀ x) hx.1.2]

noncomputable def crossFrameKernelProduct (h₁ : Q a₁ * Q a₁ = Q a₁)
    (w : X × (P₀ a₀).ker) : X × (P₁ a₁).ker :=
  (w.1, crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ h₁ w.1 w.2)

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace E₀] [CompleteSpace E₁]

theorem crossFrameWindow_isOpen {n : ℕ∞ω}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
    (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U) (hU : IsOpen U) :
    IsOpen (crossFrameWindow f₀ f₁ Q U a₀ a₁) := by
  have hP₁ := actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP
  exact (kernelWindow_isOpen P₀ U a₀ hU
    (kernelTransport_contDiffOn P₀ U a₀ hP).continuousOn).inter
      (kernelWindow_isOpen P₁ U a₁ hU (kernelTransport_contDiffOn P₁ U a₁ hP₁).continuousOn)

theorem crossFrameKernelCoefficient_contDiffOn {n : ℕ∞ω}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
    (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U) (h₁ : Q a₁ * Q a₁ = Q a₁) :
    ContDiffOn ℝ n (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ h₁)
      (crossFrameWindow f₀ f₁ Q U a₀ a₁) := by
  let W : Set X := crossFrameWindow f₀ f₁ Q U a₀ a₁
  have ha : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) W :=
    hA.mono (fun _ hx => hx.1.1)
  have s0 : ContDiffOn ℝ n S₀ W :=
    (kernelTransport_contDiffOn P₀ U a₀ hP).mono (fun _ hx => hx.1.1)
  have s1 : ContDiffOn ℝ n (fun x => (S₁ x)⁻¹ʳ) W :=
    (kernelTransport_inverse_contDiffOn P₁ U a₁
      (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP)).mono (fun _ hx => hx.2)
  exact contDiffOn_const.clm_comp (s1.clm_comp ((ha.clm_comp s0).clm_comp contDiffOn_const))

theorem crossFrameKernelProduct_contDiffOn {n : ℕ∞ω}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
    (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U) (h₁ : Q a₁ * Q a₁ = Q a₁) :
    ContDiffOn ℝ n (crossFrameKernelProduct f₀ f₁ Q a₀ a₁ h₁)
      (Prod.fst ⁻¹' crossFrameWindow f₀ f₁ Q U a₀ a₁) := by
  have h := (crossFrameKernelCoefficient_contDiffOn f₀ f₁ Q U a₀ a₁ hA hP h₁).comp
    (contDiff_fst.contDiffOn
      (s := (Prod.fst : X × (P₀ a₀).ker → X) ⁻¹' crossFrameWindow f₀ f₁ Q U a₀ a₁))
    (fun _ hx => hx)
  exact contDiff_fst.contDiffOn.prodMk (h.clm_apply contDiff_snd.contDiffOn)

theorem crossFrameKernelProduct_reverse_contDiffOn {n : ℕ∞ω}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
    (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U) (h₀ : Q a₀ * Q a₀ = Q a₀) :
    ContDiffOn ℝ n (crossFrameKernelProduct f₁ f₀ Q a₁ a₀ h₀)
      (Prod.fst ⁻¹' crossFrameWindow f₀ f₁ Q U a₀ a₁) :=
  (crossFrameKernelProduct_contDiffOn f₁ f₀ Q U a₁ a₀
      (actualAmbientFrameReverse_contDiffOn f₀ f₁ hA)
      (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP) h₀).mono
    (fun _ hx => ⟨hx.2,hx.1⟩)

end Smooth

end Cannas.ActualMovingKernel
