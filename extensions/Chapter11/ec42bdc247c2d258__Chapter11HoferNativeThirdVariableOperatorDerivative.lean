import CannasHarness.Chapter11HoferNativeBishopSecondLinearizedEquation

/-! Differentiate the actual varying operators with two or three
genuine curried slots. The two- and three-slot rules are reusable
without assuming a particular coefficient or a frozen operator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18300000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Function Metric Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem native_bishop_CR_two_varying_operator_slots_derivative
    (A : P→F→L[ℝ](F→L[ℝ]F)) (p q : P→F) (z w : P)
    (hA : DifferentiableAt ℝ A z) (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) :
    let u := fun y=>A y (p y) (q y)
    DifferentiableAt ℝ u z ∧
      fderiv ℝ u z w=fderiv ℝ A z w (p z) (q z)+
        A z (fderiv ℝ p z w) (q z)+A z (p z) (fderiv ℝ q z w) := by
  intro u
  have hu := (hA.hasFDerivAt.clm_apply hp.hasFDerivAt).clm_apply hq.hasFDerivAt
  refine ⟨hu.differentiableAt,?_⟩
  change HasFDerivAt u _ z at hu
  rw [hu.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

theorem native_bishop_CR_three_varying_operator_slots_derivative
    (A : P→F→L[ℝ](F→L[ℝ](F→L[ℝ]F))) (p q r : P→F) (z w : P)
    (hA : DifferentiableAt ℝ A z) (hp : DifferentiableAt ℝ p z)
    (hq : DifferentiableAt ℝ q z) (hr : DifferentiableAt ℝ r z) :
    let u := fun y=>A y (p y) (q y) (r y)
    DifferentiableAt ℝ u z ∧
      fderiv ℝ u z w=fderiv ℝ A z w (p z) (q z) (r z)+
        A z (fderiv ℝ p z w) (q z) (r z)+A z (p z) (fderiv ℝ q z w) (r z)+
        A z (p z) (q z) (fderiv ℝ r z w) := by
  intro u
  have hpD := HasFDerivAt.clm_apply (G:=F) (H:=F→L[ℝ](F→L[ℝ]F)) (c:=A) (u:=p)
    hA.hasFDerivAt hp.hasFDerivAt
  have hqD := HasFDerivAt.clm_apply (G:=F) (H:=F→L[ℝ]F) (c:=fun y=>A y (p y)) (u:=q)
    hpD hq.hasFDerivAt
  have hu := HasFDerivAt.clm_apply (G:=F) (H:=F) (c:=fun y=>A y (p y) (q y)) (u:=r)
    hqD hr.hasFDerivAt
  refine ⟨hu.differentiableAt,?_⟩
  change HasFDerivAt u _ z at hu
  rw [hu.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

#print axioms native_bishop_CR_two_varying_operator_slots_derivative
#print axioms native_bishop_CR_three_varying_operator_slots_derivative
end CannasHarness.Smooth.Ch11HoferNativeBubble
