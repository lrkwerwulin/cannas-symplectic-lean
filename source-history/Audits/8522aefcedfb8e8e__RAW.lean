import CannasHarness.Chapter24ActualHW18NativeProjectionReduction
import CannasHarness.Chapter24ActualHW18NativeLevelTangent
import CannasHarness.Chapter24ActualHW18ReducedSmoothDynamics
import CannasHarness.Chapter24ActualHW18HeightTurningInterval

/-! Actual original nonzero spherical pendulum: genuine symplectic
reduction and the full diagram in the same quotient coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Function Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalReducedPendulum
attribute [local instance] finrank_real_complex_fact'
local instance rawFullHW18SixFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)
local notation "JR" => 𝓘(ℝ,ℝ)

theorem raw_actual_reduced_system {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    (actualPendulumReducedForm hj).IsSymplectic ∧
    ContMDiff JZ JR ∞ (actualPendulumReducedHamiltonian hj) ∧
    (∀ p : MomentumLevel j,
      actualPendulumReducedHamiltonian hj (pendulumOrbitProjection p) =
        actualSphericalPendulumEnergy p.val) ∧
    ContMDiff JC JZ ∞ (actualOrbitFromLevelCoordinates hj) ∧
    ∀ q : PendulumLevelCoordinates,
      Surjective (show PendulumLevelModel →L[ℝ] PendulumReducedModel from
        mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q) ∧
      (∀ v w : PendulumLevelModel,
        Form.eval₂ (actualPendulumReducedForm hj) (actualOrbitFromLevelCoordinates hj q)
          (mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q v)
          (mfderiv JC JZ (actualOrbitFromLevelCoordinates hj) q w) =
        Form.eval₂ (-Form.exteriorDerivative nativeSphericalPendulumLiouville)
          ((actualPendulumLevelHeightProduct hj).symm q).val
          (mfderiv JC PhaseI (fun x => ((actualPendulumLevelHeightProduct hj).symm x).val) q v)
          (mfderiv JC PhaseI (fun x => ((actualPendulumLevelHeightProduct hj).symm x).val) q w)) := by
  letI := actualPendulumOrbitCharts hj
  refine ⟨actualPendulumReducedForm_symplectic hj,actualPendulumReducedHamiltonian_smooth hj,
    actualPendulumReducedHamiltonian_is_original hj,actualOrbitFromLevelCoordinates_smooth hj,?_⟩
  intro q
  refine ⟨?_,actualPendulumReducedForm_literal_pullback hj q⟩
  rw [actualOrbitFromLevelCoordinates_mfderiv hj]
  exact fun v => ⟨(0,v),rfl⟩

theorem raw_actual_regular_level_tangent {j : ℝ} (hj : j ≠ 0) (q : PendulumLevelCoordinates) :
    let F : PendulumLevelCoordinates → Phase := fun x => ((actualPendulumLevelHeightProduct hj).symm x).val
    let L : PendulumLevelModel →L[ℝ] PendulumPhaseModel := mfderiv JC PhaseI F q
    let D : PendulumPhaseModel →L[ℝ] ℝ := mfderiv PhaseI JR nativeAngularMomentum (F q)
    Injective L ∧ LinearMap.range L.toLinearMap = LinearMap.ker D.toLinearMap :=
  ⟨actualLevelCoordinateParameter_mfderiv_injective hj q,actualLevelCoordinateParameter_ker_tangent hj q⟩

theorem raw_actual_reduced_Hamilton_equations {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    let z := (actualPendulumReducedChart hj p).1
    let k := (actualPendulumReducedChart hj p).2
    let X : PendulumReducedModel := ((1-z^2)*k,z*k^2-1-j^2*z/(1-z^2)^2)
    actualPendulumReducedHamiltonianVector hj p = X ∧
    ∃! Y : TangentSpace JZ p, ∀ v : TangentSpace JZ p,
      Form.eval₂ (actualPendulumReducedForm hj) p Y v =
        mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p v :=
  ⟨actualPendulumReducedHamiltonianVector_components hj p,actualPendulumReducedHamiltonianVector_unique hj p⟩

theorem raw_actual_reduced_energy_diagram {j : ℝ} (hj : j ≠ 0) :
    ∃ c ∈ Ioo (-1 : ℝ) 1,
      IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c ∧
      (∀ h < sphericalEffectiveHeightPotential j c, ∀ q : ActualPendulumOrbit j,
          actualPendulumReducedHamiltonian hj q ≠ h) ∧
      (∀ q : ActualPendulumOrbit j,
          actualPendulumReducedHamiltonian hj q = sphericalEffectiveHeightPotential j c ↔
            actualPendulumReducedChart hj q = (c,0)) ∧
      (∀ h > sphericalEffectiveHeightPotential j c,
        ∃ a b : ℝ, a < c ∧ c < b ∧ a ∈ Ioo (-1) 1 ∧ b ∈ Ioo (-1) 1 ∧
          sphericalHeightEnergyBranch j h a = 0 ∧ sphericalHeightEnergyBranch j h b = 0 ∧
          (∀ z ∈ Ioo a b, 0 < sphericalHeightEnergyBranch j h z) ∧
        ∀ q : ActualPendulumOrbit j,
          let p := actualPendulumReducedChart hj q
          actualPendulumReducedHamiltonian hj q = h ↔
            p.1 ∈ Icc a b ∧
              (p.2 = sphericalHeightEnergyBranch j h p.1 ∨ p.2 = -sphericalHeightEnergyBranch j h p.1)) := by
  obtain ⟨c,⟨hc,hm⟩,_⟩ := sphericalEffectiveHeightPotential_uniqueMinimum j hj
  refine ⟨c,hc,hm,?_,?_,?_⟩
  · intro h hlt q
    let d := actualPendulumReducedHeightMomentum hj q
    exact actualHeightEnergy_no_lower_levels j hm hlt d.1 d.2
  · intro q
    let d := actualPendulumReducedHeightMomentum hj q
    have h := actualHeightEnergy_bottom_level j hj hc hm d.1 d.2
    exact h.trans (⟨fun he => Prod.ext he.1 he.2,
      fun he => ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩)
  · intro h hlt
    obtain ⟨a,b,ha,hb,ha0,hb0,hza,hzb,hpos,hgraph⟩ :=
      actualSphericalHeightEnergy_upper_diagram j hj h c hc hlt
    refine ⟨a,b,ha,hb,ha0,hb0,hza,hzb,hpos,?_⟩
    intro q
    let d := actualPendulumReducedHeightMomentum hj q
    exact hgraph d.1 d.2

#print axioms raw_actual_reduced_system
#print axioms raw_actual_regular_level_tangent
#print axioms raw_actual_reduced_Hamilton_equations
#print axioms raw_actual_reduced_energy_diagram
end CannasHarness.Smooth.Ch24HW18.OriginalReducedPendulum
