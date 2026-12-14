import CannasHarness.Chapter19ActualInverseSquarePotential

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.RAW.Chapter19ActualInverseSquarePotential
open CannasHarness.Chapter19ActualInverseSquarePotential

/-- At distance two on the first coordinate ray, coefficient minus one
gives force norm one quarter and radial pairing minus one half. -/
theorem literal_inward_force_at_two :
    let q : Position := EuclideanSpace.single (0 : Fin 3) (2:ℝ)
    ‖force (-1) q‖ = 1/4 ∧ ⟪force (-1) q,q⟫_ℝ = -1/2 := by
  let q : Position := EuclideanSpace.single (0 : Fin 3) (2:ℝ)
  have hnorm : ‖q‖ = ‖(2:ℝ)‖ :=
    PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (0:Fin 3) 2
  have hn : ‖q‖ = 2 := by simpa using hnorm
  have hq : q ≠ 0 := by
    apply norm_ne_zero_iff.mp
    norm_num [hn]
  constructor
  · rw [force_has_exact_inverse_square_norm (-1) hq,hn]
    norm_num
  · rw [force,real_inner_smul_left,real_inner_self_eq_norm_sq,hn]
    norm_num

#print axioms literal_inward_force_at_two
end CannasHarness.RAW.Chapter19ActualInverseSquarePotential
