import CannasHarness.Chapter24ActualHW18RelativeEquilibriumRigidity

/-! Original audit for Homework 18 (8), including the meaning of the
horizontal curves in Homework 18 (4). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalRelativeEquilibriumAudit

local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JR" => 𝓘(ℝ,ℝ)

theorem raw_original_HW18_8_unique_equilibrium {j : ℝ} (hj : j ≠ 0) :
    ∃! q : ActualPendulumOrbit j, actualPendulumReducedHamiltonianVector hj q = 0 :=
  actualReducedPendulum_uniqueEquilibrium hj

theorem raw_original_HW18_8_nonempty_original_lift {j : ℝ} (q : ActualPendulumOrbit j) :
    ∃ p : MomentumLevel j, pendulumOrbitProjection p = q := by
  induction q using Quotient.ind with
  | _ p => exact ⟨p,rfl⟩

theorem raw_original_HW18_8_relative_equilibrium_is_original_horizontal_flow
    {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j)
    (h : actualPendulumReducedHamiltonianVector hj (pendulumOrbitProjection p) = 0) (t₀ : ℝ) :
    let z := axialHeight p.val.proj
    let c := actualPendulumRelativeRotationRate hj p
    let η := actualPendulumRelativeOrbit hj p t₀
    let JFlow : ℝ → Phase := fun t => (actualPendulumMomentumRotation p t).val
    z < 0 ∧ j^2*z+(1-z^2)^2=0 ∧ c = j/(1-z^2) ∧ c ≠ 0 ∧ η t₀ = p ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) univ ∧
    (∀ t, pendulumOrbitProjection (η t) = pendulumOrbitProjection p) ∧
    (∀ t, MDifferentiableAt JR IP JFlow t ∧
      IsActualSphericalPendulumMomentumVector (JFlow t) (mfderiv JR IP JFlow t (1 : ℝ))) ∧
    (∀ t, (η t).val = JFlow ((t-t₀)*c)) ∧
    (∀ t, mfderiv IP JR actualSphericalPendulumEnergy (η t).val =
      c • mfderiv IP JR nativeAngularMomentum (η t).val) ∧
    Set.range (fun t : ℝ => (η t).val.proj) = {q : Sphere | axialHeight q = z} := by
  let z := axialHeight p.val.proj
  have hc : actualPendulumRelativeRotationRate hj p = j/(1-z^2) := by
    unfold actualPendulumRelativeRotationRate sphericalAngularSpeed
    rw [actualPendulumReducedChart_height_eq_base]
  have hZ :
      (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1.val = z :=
    actualPendulumReducedChart_height_eq_base hj p
  have hs := actualReducedPendulumEquilibrium_south_balance hj (pendulumOrbitProjection p) h
  change (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1.val < 0 ∧
    (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).2 = 0 ∧
    j^2*(actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1.val +
    (1-(actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1.val^2)^2=0 at hs
  rw [hZ] at hs
  exact ⟨hs.1,hs.2.2,hc,actualPendulumRelativeRotationRate_ne_zero hj p,
    actualPendulumRelativeOrbit_start hj p t₀,actualPendulumRelativeOrbit_is_original hj p h t₀,
    actualPendulumRelativeOrbit_projects hj p t₀,actualPendulumMomentumRotation_is_JHamiltonian hj p,
    fun _ => rfl,actualPendulumRelativeOrbit_dH_eq_dJ_multiple hj p h t₀,
    actualPendulumRelativeOrbit_projects_to_whole_latitude hj p t₀⟩

theorem raw_original_HW18_8_all_original_curves_through_equilibrium_rotate {j : ℝ} (hj : j ≠ 0)
    (η : ℝ → MomentumLevel j) {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hq : actualPendulumReducedHamiltonianVector hj (pendulumOrbitProjection (η t₀)) = 0) :
    EqOn η (actualPendulumRelativeOrbit hj (η t₀) t₀) U :=
  actualOriginalTrajectory_through_relativeEquilibrium_eq_rotation hj η hU hConn hη ht₀ hq

#print axioms raw_original_HW18_8_unique_equilibrium
#print axioms raw_original_HW18_8_nonempty_original_lift
#print axioms raw_original_HW18_8_relative_equilibrium_is_original_horizontal_flow
#print axioms raw_original_HW18_8_all_original_curves_through_equilibrium_rotate
end CannasHarness.Smooth.Ch24HW18.OriginalRelativeEquilibriumAudit
