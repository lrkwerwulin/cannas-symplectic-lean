import CannasHarness.Chapter19ActualTwoMassRigidRod

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter19ActualTwoMassRigidRod
open CannasHarness.Chapter19ActualTwoMassRigidRod

/-- On true vectors 0 and 5e₁, masses 2 and 3 give center coordinate
3, and the separated original kinetic expression is exactly 75/2. -/
theorem literal_unequal_masses_center_and_kinetic :
    let d : Position := PiLp.single 2 (0:Fin 3) (5:ℝ)
    (centerAxisMap 2 3 (0,d)).1 0 = 3 ∧
      centerAxisKinetic 2 3 (centerAxisMap 2 3 (0,d)) = 75/2 := by
  let d : Position := PiLp.single 2 (0:Fin 3) (5:ℝ)
  have hN : ‖d‖ = ‖(5:ℝ)‖ :=
    PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (0:Fin 3) 5
  have hn : ‖d‖ = 5 := by simpa using hN
  constructor
  · change (centerAxisMap 2 3 (0,d)).1 0 = 3
    rw [centerAxisMap_formula]
    norm_num [firstMassRatio,secondMassRatio,d]
  · change centerAxisKinetic 2 3 (centerAxisMap 2 3 (0,d)) = 75/2
    rw [← original_kinetic_center_axis (by norm_num) (by norm_num)]
    change (2:ℝ)*‖(0:Position)‖^2/2+3*‖d‖^2/2 = 75/2
    norm_num [hn]

#print axioms literal_unequal_masses_center_and_kinetic
end CannasHarness.RAW.Chapter19ActualTwoMassRigidRod
