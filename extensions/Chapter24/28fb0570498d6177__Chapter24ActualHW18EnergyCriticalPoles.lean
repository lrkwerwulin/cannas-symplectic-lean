import CannasHarness.Chapter24ActualHW18PolarDependenceClassification
import CannasHarness.Chapter24ActualHW18QuadratureLift

/-! The complete critical set of H itself, rather than the simultaneous
critical set of H and J, on the true spherical cotangent bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance energyCriticalPolesFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

abbrev sphericalSouthEquilibrium : Phase := actualPendulumZeroCovector southPole
abbrev sphericalNorthEquilibrium : Phase := actualPendulumZeroCovector northPole

theorem actualPendulumEnergyCritical_covector_zero (p : Phase)
    (h : actualPendulumEnergyDifferential p = 0) : (show DualModel from p.snd) = 0 := by
  have hv := (actualPendulumVerticalDirectionalPair p).1
  rw [h] at hv
  change (0 : ℝ) = ‖actualPendulumAmbientMetricDual p‖^2 at hv
  exact (actualPendulumAmbientMetricDual_eq_zero_iff p).1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hv.symm))

theorem actualPendulumEnergyCritical_nonpolar_impossible (q : AxialBand) (j k : ℝ) :
    actualPendulumEnergyDifferential (actualAxialCovector q j k) ≠ 0 := by
  intro h
  let z := (bandHeight q).val
  have hw (v : PendulumVaryingModel) :=
    ((actualAxialCovector_native_differentials q j k).2 v).2
  have hk := hw ((0,(0,1)),0)
  rw [h] at hk
  change (0 : ℝ) = sphericalAngularSpeed j z*0 +
    ((1-z^2)*k*1-(z*k^2-sphericalHeightPotentialSlope j z)*0) at hk
  have hk' : k = 0 := (mul_eq_zero.mp (by linarith : (1-z^2)*k=0)).resolve_left
    (axialRadicand_positive (bandHeight q)).ne'
  have hj := hw ((0,(0,0)),1)
  rw [h] at hj
  change (0 : ℝ) = (j/(1-z^2))*1 + ((1-z^2)*k*0-
    (z*k^2-sphericalHeightPotentialSlope j z)*0) at hj
  have hj' : j=0 := (div_eq_zero_iff.mp (by linarith : j/(1-z^2)=0)).resolve_right
    (axialRadicand_positive (bandHeight q)).ne'
  have hz := hw ((0,(1,0)),0)
  rw [h] at hz
  change (0 : ℝ) = sphericalAngularSpeed j z*0 +
    ((1-z^2)*k*0-(z*k^2-(1+j^2*z/(1-z^2)^2))*1) at hz
  rw [hk',hj'] at hz
  norm_num at hz

theorem actualSphericalPendulumEnergy_critical_iff (p : Phase) :
    actualPendulumEnergyDifferential p = 0 ↔
      p = sphericalSouthEquilibrium ∨ p = sphericalNorthEquilibrium := by
  constructor
  · intro h
    have hα := actualPendulumEnergyCritical_covector_zero p h
    have hp : horizontal p.proj.val = 0 := by
      by_contra! hP
      let q : AxialBand := ⟨p.proj,hP⟩
      obtain ⟨k,hk⟩ := actualAxialCovector_exhausts q p rfl
      exact actualPendulumEnergyCritical_nonpolar_impossible q (nativeAngularMomentum p) k (hk ▸ h)
    have hz : p = actualPendulumZeroCovector p.proj := Bundle.TotalSpace.ext rfl (heq_of_eq hα)
    rcases (axial_is_north_or_south p.proj).mp hp with hn|hs
    · exact Or.inr (hz.trans (congrArg actualPendulumZeroCovector hn))
    · exact Or.inl (hz.trans (congrArg actualPendulumZeroCovector hs))
  · rintro (rfl|rfl)
    · exact actualPolarEnergyDifferential_zero_of_zero_covector _ southPole_horizontal rfl
    · exact actualPolarEnergyDifferential_zero_of_zero_covector _ northPole_horizontal rfl

theorem actualSphericalPendulum_equilibrium_iff (p : Phase) :
    IsActualSphericalPendulumHamiltonianVector p 0 ↔
      p = sphericalSouthEquilibrium ∨ p = sphericalNorthEquilibrium := by
  rw [← actualSphericalPendulumEnergy_critical_iff]
  have hz (v : PendulumPhaseModel) :
      Form.eval₂ nativeSphericalPendulumCanonical p 0 v = 0 :=
    (nativeSphericalPendulumCanonical p).map_coord_zero 0 rfl
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    have hw := h.2 w
    change Form.eval₂ nativeSphericalPendulumCanonical p 0 w = actualPendulumEnergyDifferential p w at hw
    rw [hz] at hw
    exact hw.symm
  · intro h
    refine ⟨actualSphericalPendulumEnergy_smooth_all.contMDiffAt.mdifferentiableAt (by simp),fun w => ?_⟩
    change Form.eval₂ nativeSphericalPendulumCanonical p 0 w = actualPendulumEnergyDifferential p w
    rw [hz,h]
    rfl

theorem actualSphericalPendulum_stationary_iff (p : Phase) :
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun _ => p) univ ↔
      p = sphericalSouthEquilibrium ∨ p = sphericalNorthEquilibrium := by
  have h := (hasMFDerivAt_const (I := JR) (I' := IP) p (0 : ℝ))
  constructor
  · intro hc
    have hz := (hc 0 (mem_univ _)).2
    rw [h.mfderiv] at hz
    exact (actualSphericalPendulum_equilibrium_iff p).1 hz
  · intro hc t _
    have h' := (hasMFDerivAt_const (I := JR) (I' := IP) p t)
    refine ⟨h'.mdifferentiableAt,?_⟩
    rw [h'.mfderiv]
    exact (actualSphericalPendulum_equilibrium_iff p).2 hc

#print axioms actualPendulumEnergyCritical_covector_zero
#print axioms actualPendulumEnergyCritical_nonpolar_impossible
#print axioms actualSphericalPendulumEnergy_critical_iff
#print axioms actualSphericalPendulum_equilibrium_iff
#print axioms actualSphericalPendulum_stationary_iff
end CannasHarness.Smooth.Ch24HW18
