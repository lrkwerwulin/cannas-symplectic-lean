import CannasHarness.Chapter19ActualKeplerRadialEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators InnerProductSpace
namespace CannasHarness.RAW.Chapter19ActualKeplerRadialEnergy
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum
  CannasHarness.Chapter19ActualKeplerRadialEnergy

/-- With mass two, q=2e₁, p=3e₂ and κ=-1, the original radial speed
is zero and the literal effective energy has the correct value 7/4. -/
theorem literal_mass_two_radial_energy :
    let q : Position := PiLp.single 2 (0:Fin 3) (2:ℝ)
    let p : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
    radialSpeed 2 q p = 0 ∧
      effectivePotential 2 (-1) (angularMomentum q p) ‖q‖ = 7/4 := by
  let q : Position := PiLp.single 2 (0:Fin 3) (2:ℝ)
  let p : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
  have hNq : ‖q‖ = ‖(2:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (0:Fin 3) 2
  have hNp : ‖p‖ = ‖(3:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (1:Fin 3) 3
  have hq : ‖q‖ = 2 := by simpa using hNq
  have hp : ‖p‖ = 3 := by simpa using hNp
  have hn : q ≠ 0 := by
    apply norm_ne_zero_iff.mp
    norm_num [hq]
  have hr : radialSpeed 2 q p = 0 := by
    rw [radialSpeed,PiLp.inner_apply,Fin.sum_univ_three]
    have h₂₀ : (2:Fin 3) ≠ 0 := by decide
    norm_num [q,p,Real.inner_apply,PiLp.single_apply,h₂₀]
  refine ⟨hr,?_⟩
  have he := mechanical_energy_eq_radial_expression (by norm_num : (2:ℝ) ≠ 0) (-1) hn p
  rw [hr] at he
  have he' : phaseEnergy 2 (-1) (q,p) = (7/4:ℝ) := by
    change ‖p‖^2 / (2*2) + (-1)/‖q‖ = _
    norm_num [hq,hp]
  rw [he'] at he
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_add] at he
  exact he.symm

#print axioms literal_mass_two_radial_energy
end CannasHarness.RAW.Chapter19ActualKeplerRadialEnergy
