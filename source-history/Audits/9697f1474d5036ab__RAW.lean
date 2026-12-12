import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian
import CannasHarness.Chapter24ActualHW18HeightTurningInterval

set_option autoImplicit false
set_option warningAsError true
open Set CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalEnergyDiagram

theorem raw_actual_below_bottom_empty (j : ℝ) (hj : j ≠ 0) (c h : ℝ)
    (hc : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : h < sphericalEffectiveHeightPotential j c) (p : MomentumLevel j) :
    actualSphericalPendulumEnergy p.val ≠ h := by
  rw [actualSphericalPendulumEnergy_descends_height_momentum hj p]
  exact actualHeightEnergy_no_lower_levels j hc hh _ _

theorem raw_actual_bottom_coordinates (j : ℝ) (hj : j ≠ 0) (c : ℝ)
    (hc : c ∈ Ioo (-1) 1) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (p : MomentumLevel j) : let e := actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)
    actualSphericalPendulumEnergy p.val = sphericalEffectiveHeightPotential j c ↔
      e.1.val = c ∧ e.2 = 0 := by
  rw [actualSphericalPendulumEnergy_descends_height_momentum hj p]
  exact actualHeightEnergy_bottom_level j hj hc hm _ _

theorem raw_actual_upper_energy_graphs (j : ℝ) (hj : j ≠ 0) (h z₀ : ℝ)
    (hz₀ : z₀ ∈ Ioo (-1) 1) (hh : sphericalEffectiveHeightPotential j z₀ < h) :
    ∃ a b : ℝ, a < z₀ ∧ z₀ < b ∧ a ∈ Ioo (-1) 1 ∧ b ∈ Ioo (-1) 1 ∧
      sphericalHeightEnergyBranch j h a = 0 ∧ sphericalHeightEnergyBranch j h b = 0 ∧
      (∀ z ∈ Ioo a b, 0 < sphericalHeightEnergyBranch j h z) ∧ ∀ p : MomentumLevel j,
      let e := actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)
      actualSphericalPendulumEnergy p.val = h ↔ e.1.val ∈ Icc a b ∧
        (e.2 = sphericalHeightEnergyBranch j h e.1.val ∨ e.2 = -sphericalHeightEnergyBranch j h e.1.val) := by
  obtain ⟨a,b,ha,hb,ha0,hb0,hza,hzb,hpos,hgraph⟩ :=
    actualSphericalHeightEnergy_upper_diagram j hj h z₀ hz₀ hh
  refine ⟨a,b,ha,hb,ha0,hb0,hza,hzb,hpos,fun p => ?_⟩
  dsimp only
  rw [actualSphericalPendulumEnergy_descends_height_momentum hj p]
  exact hgraph _ _

#print axioms raw_actual_below_bottom_empty
#print axioms raw_actual_bottom_coordinates
#print axioms raw_actual_upper_energy_graphs
end CannasHarness.Smooth.Ch24HW18.OriginalEnergyDiagram
