import CannasHarness.Chapter11HoferNativeThirdVariableOperatorDerivative

/-! The literal derivative of the already verified exact four-term
second forcing. The coordinate chart, coefficient and signed source
are not replaced. Third operator derivatives are true nested
Fréchet derivatives with explicit slot order. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1320000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRThirdJet (f : P→F) (e v w : P) : P→F :=
  nativeBishopCRJet (nativeBishopCRSecondJet f e v) w

def nativeBishopCRTwiceForceVariation
    (A : F→F→L[ℝ]F) (f : P→F) (e v w z : P) : F :=
  let B := fderiv ℝ A (f z)
  let C := fderiv ℝ (fderiv ℝ A) (f z)
  let D := fderiv ℝ (fderiv ℝ (fderiv ℝ A)) (f z)
  let q := fun d=>nativeBishopCRJet f d z
  let H := fun d d'=>nativeBishopCRSecondJet f d d' z
  let T := fun d d' d''=>nativeBishopCRThirdJet f d d' d'' z
  (C (q w) (q v) (H e domainS)+B (H v w) (H e domainS)+B (q v) (T e domainS w))+
  (D (q w) (q v) (q e) (q domainS)+C (H v w) (q e) (q domainS)+
    C (q v) (H e w) (q domainS)+C (q v) (q e) (H domainS w))+
  (C (q w) (H e v) (q domainS)+B (T e v w) (q domainS)+B (H e v) (H domainS w))+
  (C (q w) (q e) (H domainS v)+B (H e w) (H domainS v)+B (q e) (T domainS v w))

theorem native_bishop_CR_true_twice_force_variation
    (A : F→F→L[ℝ]F) (f : P→F) (z e v w : P)
    (hf : ContDiffAt ℝ ∞ f z) (hA : ContDiffAt ℝ ∞ A (f z)) :
    DifferentiableAt ℝ (nativeBishopCRTwiceLinearizedForce A f e v) z ∧
      fderiv ℝ (nativeBishopCRTwiceLinearizedForce A f e v) z w=
        nativeBishopCRTwiceForceVariation A f e v w z := by
  letI : NormedAddCommGroup (F→L[ℝ]F) := inferInstance
  letI : NormedSpace ℝ (F→L[ℝ]F) := inferInstance
  letI : NormedAddCommGroup (F→L[ℝ](F→L[ℝ]F)) := inferInstance
  letI : NormedSpace ℝ (F→L[ℝ](F→L[ℝ]F)) := inferInstance
  letI : NormedAddCommGroup (F→L[ℝ](F→L[ℝ](F→L[ℝ]F))) := inferInstance
  letI : NormedSpace ℝ (F→L[ℝ](F→L[ℝ](F→L[ℝ]F))) := inferInstance
  let D₁ := fderiv ℝ A∘f
  let D₂ := fderiv ℝ (fderiv ℝ A)∘f
  let Q := fun d=>nativeBishopCRJet f d
  let H := fun d d'=>nativeBishopCRSecondJet f d d'
  let F₁ := fun y=>D₁ y (Q v y) (H e domainS y)
  let F₂ := fun y=>D₂ y (Q v y) (Q e y) (Q domainS y)
  let F₃ := fun y=>D₁ y (H e v y) (Q domainS y)
  let F₄ := fun y=>D₁ y (Q e y) (H domainS v y)
  have hfD := (hf.differentiableAt (by simp)).hasFDerivAt
  have hA₁ : ContDiffAt ℝ ∞ (fderiv ℝ A) (f z) := hA.fderiv_right (m:=∞) (by simp)
  have hA₂ : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ A)) (f z) := by
    have hh := ContDiffAt.fderiv_right (f:=fderiv ℝ A) (m:=1) hA₁
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
    exact hh.differentiableAt one_ne_zero
  have hD₁ : HasFDerivAt D₁
      ((fderiv ℝ (fderiv ℝ A) (f z)).comp (fderiv ℝ f z)) z :=
    (hA₁.differentiableAt (by simp)).hasFDerivAt.comp z hfD
  have hD₂ : HasFDerivAt D₂
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ A)) (f z)).comp (fderiv ℝ f z)) z :=
    HasFDerivAt.comp z (f:=f) (g:=fderiv ℝ (fderiv ℝ A)) hA₂.hasFDerivAt hfD
  have hQC (d : P) : ContDiffAt ℝ ∞ (Q d) z :=
    (ContinuousLinearMap.apply ℝ F d).contDiff.contDiffAt.comp z (hf.fderiv_right (by simp))
  have hHC (d d' : P) : ContDiffAt ℝ ∞ (H d d') z :=
    (ContinuousLinearMap.apply ℝ F d').contDiff.contDiffAt.comp z ((hQC d).fderiv_right (by simp))
  have hOne := native_bishop_CR_two_varying_operator_slots_derivative
    D₁ (Q v) (H e domainS) z w hD₁.differentiableAt ((hQC v).differentiableAt (by simp))
    ((hHC e domainS).differentiableAt (by simp))
  have hTwo := native_bishop_CR_three_varying_operator_slots_derivative
    D₂ (Q v) (Q e) (Q domainS) z w hD₂.differentiableAt
    ((hQC v).differentiableAt (by simp)) ((hQC e).differentiableAt (by simp))
    ((hQC domainS).differentiableAt (by simp))
  have hThree := native_bishop_CR_two_varying_operator_slots_derivative
    D₁ (H e v) (Q domainS) z w hD₁.differentiableAt ((hHC e v).differentiableAt (by simp))
    ((hQC domainS).differentiableAt (by simp))
  have hFour := native_bishop_CR_two_varying_operator_slots_derivative
    D₁ (Q e) (H domainS v) z w hD₁.differentiableAt ((hQC e).differentiableAt (by simp))
    ((hHC domainS v).differentiableAt (by simp))
  have hEq : nativeBishopCRTwiceLinearizedForce A f e v=fun y=>F₁ y+F₂ y+F₃ y+F₄ y := by
    funext y
    simp only [nativeBishopCRTwiceLinearizedForce,F₁,F₂,F₃,F₄,D₁,D₂,Function.comp_apply,
      iteratedFDeriv_two_apply,Q,H]; rfl
  have hSum := (((hOne.1.hasFDerivAt.add hTwo.1.hasFDerivAt).add hThree.1.hasFDerivAt).add
    hFour.1.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall (fun y=>congrFun hEq y))
  refine ⟨hSum.differentiableAt,?_⟩
  rw [hSum.fderiv]
  simp only [add_apply,hOne.2,hTwo.2,hThree.2,hFour.2,hD₁.fderiv,hD₂.fderiv,
    ContinuousLinearMap.comp_apply]; rfl

#print axioms native_bishop_CR_true_twice_force_variation
end CannasHarness.Smooth.Ch11HoferNativeBubble
