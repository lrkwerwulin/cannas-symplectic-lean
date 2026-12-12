import CannasHarness.Chapter24ActualHW18LevelCanonicalReduction
import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

/-! Audit of original HW18 (6) in actual nonzero momentum coordinates.
Continuity, smoothness and quotient projection come from the honest
genuine cotangent lift, not an abstract symplectic quotient premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalLevelCanonical
attribute [local instance] finrank_real_complex_fact'
local instance rawActualLevelFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))

theorem raw_actual_orbit_coordinates {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    (actualPendulumLevelHeightProduct hj p).2 =
      actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p) :=
  (actualPendulumLevelHeightProduct_projection hj p).symm

theorem raw_original_restriction {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates)
    (v w : PendulumLevelModel) :
    let P : PendulumLevelCoordinates → Phase := fun x => ((actualPendulumLevelHeightProduct hj).symm x).val
    Form.eval₂ (-Form.exteriorDerivative nativeSphericalPendulumLiouville) (P q)
      (mfderiv JC PhaseI P q v) (mfderiv JC PhaseI P q w) =
      v.2.1 * w.2.2 - w.2.1 * v.2.2 :=
  actualPendulumLevel_canonical_from_reduced j q v w

theorem raw_original_round_energy {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates) :
    actualSphericalPendulumEnergy ((actualPendulumLevelHeightProduct hj).symm q).val =
      ((1 - q.2.1.val^2) * q.2.2^2 + j^2 / (1 - q.2.1.val^2))/2 + q.2.1.val := by
  let p := (actualPendulumLevelHeightProduct hj).symm q
  have hc : actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p) = q.2 :=
    (actualPendulumLevelHeightProduct_projection hj p).trans
      (congrArg Prod.snd ((actualPendulumLevelHeightProduct hj).apply_symm_apply q))
  change actualSphericalPendulumEnergy p.val = _
  rw [actualSphericalPendulumEnergy_descends_height_momentum hj p,hc]
  rfl

#print axioms raw_actual_orbit_coordinates
#print axioms raw_original_restriction
#print axioms raw_original_round_energy
end CannasHarness.Smooth.Ch24HW18.OriginalLevelCanonical
