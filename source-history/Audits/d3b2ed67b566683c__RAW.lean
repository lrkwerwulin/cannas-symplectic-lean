import CannasHarness.Chapter30ActualKernelCrossFrameCharts

namespace Cannas.ActualMovingKernel.CrossFrameRaw

open Set
open scoped Ring ContDiff

section Literal

variable {X E₀ E₁ : Type*} {V : X → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (Q : ∀ x, V x →L[ℝ] V x) (U : Set X) (a₀ a₁ : X)
  (hA : ContDiffOn ℝ ∞ (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
  (hP : ContDiffOn ℝ ∞ (actualProjectionInFrame f₀ Q) U)
  (ha₀ : a₀ ∈ U) (ha₁ : a₁ ∈ U) (idem : ∀ x ∈ U, Q x * Q x = Q x)

local notation "P₀" => (actualProjectionInFrame f₀ Q)
local notation "P₁" => (actualProjectionInFrame f₁ Q)
local notation "S₀" => (kernelTransport P₀ a₀)
local notation "S₁" => (kernelTransport P₁ a₁)
local notation "W" => (crossFrameWindow f₀ f₁ Q U a₀ a₁)

example (x : X) (v : E₀) :
    P₁ x (f₁ x ((f₀ x).symm v)) = f₁ x ((f₀ x).symm (P₀ x v)) :=
  actualProjectionInFrames_intertwine f₀ f₁ Q x v

example : ContDiffOn ℝ ∞ (fun x =>
    ((f₁ x).symm.trans (f₀ x) : E₁ →L[ℝ] E₀)) U :=
  actualAmbientFrameReverse_contDiffOn f₀ f₁ hA

example : ContDiffOn ℝ ∞ P₁ U :=
  actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP

example (hU : IsOpen U) :
    IsOpen (kernelWindow P₀ U a₀ ∩ kernelWindow P₁ U a₁) :=
  crossFrameWindow_isOpen f₀ f₁ Q U a₀ a₁ hA hP hU

example (x : X) (hx : x ∈ W) (v : (P₀ a₀).ker) :
    (crossFrameKernelCoefficient f₀ f₁ Q a₀ a₁ (idem a₁ ha₁) x v : E₁) =
      (S₁ x)⁻¹ʳ (f₁ x ((f₀ x).symm (S₀ x v))) :=
  crossFrameKernelCoefficient_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem hx v

example (x : X) (hx : x ∈ W) (v : (P₁ a₁).ker) :
    (crossFrameKernelCoefficient f₁ f₀ Q a₁ a₀ (idem a₀ ha₀) x v : E₀) =
      (S₀ x)⁻¹ʳ (f₀ x ((f₁ x).symm (S₁ x v))) :=
  crossFrameKernelCoefficient_reverse_value f₀ f₁ Q U a₀ a₁ ha₀ ha₁ idem hx v

example : ContDiffOn ℝ ∞ (crossFrameKernelProduct f₀ f₁ Q a₀ a₁ (idem a₁ ha₁))
    (Prod.fst ⁻¹' W) :=
  crossFrameKernelProduct_contDiffOn f₀ f₁ Q U a₀ a₁ hA hP (idem a₁ ha₁)

example : ContDiffOn ℝ ∞ (crossFrameKernelProduct f₁ f₀ Q a₁ a₀ (idem a₀ ha₀))
    (Prod.fst ⁻¹' W) :=
  crossFrameKernelProduct_reverse_contDiffOn f₀ f₁ Q U a₀ a₁ hA hP (idem a₀ ha₀)

noncomputable example : (W × (P₀ a₀).ker) ≃ₜ (W × (P₁ a₁).ker) :=
  crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem

example (w : W × (P₀ a₀).ker) :
    let z := crossFrameKernelHomeomorph f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w
    let c₀ := kernelChart P₀ U a₀ hP ha₀
      (fun x hx => actualProjectionInFrame_idempotent f₀ Q x (idem x hx))
    let c₁ := kernelChart P₁ U a₁ (actualProjectionSecondFrame_contDiffOn f₀ f₁ Q hA hP) ha₁
      (fun x hx => actualProjectionInFrame_idempotent f₁ Q x (idem x hx))
    (f₁ w.1.1).symm (c₁ (⟨w.1.1,w.1.2.2⟩, z.2)).1.2 =
      (f₀ w.1.1).symm (c₀ (⟨w.1.1,w.1.2.1⟩, w.2)).1.2 :=
  crossFrameKernelCharts_intrinsic_agree f₀ f₁ Q U a₀ a₁ hA hP ha₀ ha₁ idem w

end Literal

section ShearingFrame

private abbrev Model := ℝ × ℝ

private noncomputable def shift (t : ℝ) : Model →L[ℝ] Model :=
  1 + t • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem shift_apply (t : ℝ) (v : Model) : shift t v = (v.1 + t*v.2, v.2) := by
  rcases v with ⟨v₁,v₂⟩
  simp [shift, smul_eq_mul]

private noncomputable def shiftUnit (t : ℝ) : (Model →L[ℝ] Model)ˣ where
  val := shift t
  inv := shift (-t)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change shift t (shift (-t) v) = v
    simp [shift_apply]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    change shift (-t) (shift t v) = v
    simp [shift_apply]

private noncomputable def frame₀ (_ : ℝ) : Model ≃L[ℝ] Model :=
  ContinuousLinearEquiv.refl ℝ Model

private noncomputable def frame₁ (t : ℝ) : Model ≃L[ℝ] Model :=
  ContinuousLinearEquiv.ofUnit (shiftUnit t)

private noncomputable def field (_ : ℝ) : Model →L[ℝ] Model :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

private theorem field_apply (t : ℝ) (v : Model) : field t v = (v.1,0) := by
  simp [field]

private theorem frameChange_smooth :
    ContDiffOn ℝ ∞ (fun t => (actualAmbientFrameChange (V := fun _ => Model)
      frame₀ frame₁ t : Model →L[ℝ] Model)) univ := by
  have hShift : ContDiff ℝ ∞ shift := contDiff_const.add (contDiff_id.smul contDiff_const)
  apply hShift.contDiffOn.congr
  intro t _
  apply ContinuousLinearMap.ext
  intro v
  rfl

private theorem firstProjection_smooth :
    ContDiffOn ℝ ∞ (actualProjectionInFrame (V := fun _ => Model) frame₀ field) univ := by
  apply (contDiffOn_const (c := field 0)).congr
  intro t _
  apply ContinuousLinearMap.ext
  intro v
  rfl

example :
    ContDiffOn ℝ ∞ (actualProjectionInFrame (V := fun _ => Model) frame₁ field) univ :=
  actualProjectionSecondFrame_contDiffOn frame₀ frame₁ field frameChange_smooth firstProjection_smooth

example :
    actualAmbientFrameChange (V := fun _ => Model) frame₀ frame₁ 1 (0,1) = (1,1) ∧
    (actualAmbientFrameChange (V := fun _ => Model) frame₀ frame₁ 1).symm (1,1) = (0,1) ∧
    actualProjectionInFrame (V := fun _ => Model) frame₁ field 1 (0,1) = (-1,0) := by
  refine ⟨?_,?_,?_⟩
  · change shift 1 (0,1) = _
    simp [shift_apply]
  · change shift (-1) (1,1) = _
    simp [shift_apply]
  · change shift 1 (field 1 (shift (-1) (0,1))) = _
    simp [shift_apply, field_apply]

end ShearingFrame

#print axioms actualAmbientFrameChange_reverse
#print axioms actualProjectionInFrame_idempotent
#print axioms actualProjectionInFrames_intertwine
#print axioms actualProjectionInFrames_conjugate
#print axioms actualAmbientFrameInverse_contDiffOn
#print axioms actualAmbientFrameReverse_contDiffOn
#print axioms actualProjectionSecondFrame_contDiffOn
#print axioms crossFrameWindow_isOpen
#print axioms crossFrameKernelCoefficient_value
#print axioms crossFrameKernelCoefficient_reverse_value
#print axioms crossFrameKernelCoefficient_left_inv
#print axioms crossFrameKernelCoefficient_contDiffOn
#print axioms crossFrameKernelProduct_contDiffOn
#print axioms crossFrameKernelProduct_reverse_contDiffOn
#print axioms crossFrameKernelHomeomorph
#print axioms crossFrameKernelHomeomorph_symm_apply
#print axioms crossFrameKernelCharts_ambient_agree
#print axioms crossFrameKernelCharts_intrinsic_agree

end Cannas.ActualMovingKernel.CrossFrameRaw
