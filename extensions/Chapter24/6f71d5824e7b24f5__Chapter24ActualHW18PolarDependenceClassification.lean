import CannasHarness.Chapter24ActualHW18PolarMomentumDifferential
import CannasHarness.Chapter24ActualHW18PolarEnergyDifferential
import CannasHarness.Chapter24ActualHW18SouthernDependentFibres

/-! Original Homework 18 (4)(a,b): both polar zero covectors are the only
points where both differentials vanish. The nonpolar south has precisely
two opposite covectors over each point. The printed southern-hemisphere
phrase includes the pole, whose actual fiber is separately classified. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance polarDependenceFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def actualPendulumZeroCovector (q : Sphere) : Phase :=
  Bundle.TotalSpace.mk' DualModel q 0

def actualPendulumVerticalRayTangent (p : Phase) : Model × DualModel :=
  (show ℝ →L[ℝ] (Model × DualModel) from mfderiv JR PhaseI (phaseScaleCurve p) (0 : ℝ)) 1

private theorem actualPendulumVerticalEval (F : Phase → ℝ) (p : Phase) (a : ℝ)
    (hF : MDifferentiableAt PhaseI JR F p)
    (hD : HasDerivAt (F ∘ phaseScaleCurve p) a 0) :
    (show Model × DualModel →L[ℝ] ℝ from mfderiv PhaseI JR F p)
      (actualPendulumVerticalRayTangent p) = a := by
  let D : ℝ →L[ℝ] (Model × DualModel) := mfderiv JR PhaseI (phaseScaleCurve p) 0
  let d : Model × DualModel →L[ℝ] ℝ := mfderiv PhaseI JR F p
  have hS : MDifferentiableAt JR PhaseI (phaseScaleCurve p) 0 :=
    (phaseScaleCurve_smooth p).contMDiffAt.mdifferentiableAt (by simp)
  have hh : fderiv ℝ (F ∘ phaseScaleCurve p) 0 = d.comp D := by
    have h := mfderiv_comp_of_eq hF hS (phaseScaleCurve_zero p)
    rw [mfderiv_eq_fderiv,phaseScaleCurve_zero] at h
    exact h
  rw [hD.hasFDerivAt.fderiv] at hh
  have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hh
  change d (D 1) = a
  simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,ContinuousLinearMap.comp_apply] using hv.symm

theorem actualPendulumVerticalDirectionalPair (p : Phase) :
    actualPendulumEnergyDifferential p (actualPendulumVerticalRayTangent p) =
      ‖actualPendulumAmbientMetricDual p‖^2 ∧
    actualPendulumMomentumDifferential p (actualPendulumVerticalRayTangent p) = nativeAngularMomentum p := by
  unfold actualPendulumEnergyDifferential actualPendulumMomentumDifferential
  rw [pendulumPhaseModel_withCorners]
  have hH : MDifferentiableAt PhaseI JR actualSphericalPendulumEnergy p :=
    actualSphericalPendulumEnergy_smooth_all.contMDiffAt.mdifferentiableAt (by simp)
  have hJ : MDifferentiableAt PhaseI JR nativeAngularMomentum p :=
    nativeAngularMomentum_smooth.contMDiffAt.mdifferentiableAt (by simp)
  exact ⟨actualPendulumVerticalEval actualSphericalPendulumEnergy p _ hH
    (actualSphericalPendulumEnergy_vertical_derivative p),
    actualPendulumVerticalEval nativeAngularMomentum p _ hJ (nativeAngularMomentum_vertical_derivative p)⟩

#print axioms actualPendulumVerticalDirectionalPair

theorem actualPolarDependence_iff_zero_covector (p : Phase) (hp : horizontal p.proj.val = 0) :
    ActualPendulumDifferentialsDependent p ↔ (show DualModel from p.snd) = 0 := by
  constructor
  · intro h
    by_contra hα
    have hJ := actualPolarMomentumDifferential_ne_zero p hp hα
    obtain ⟨a,ha⟩ := (actualPendulumDependent_iff_proportional_of_momentum_ne p hJ).mp h
    let v := actualPendulumVerticalRayTangent p
    have hd := actualPendulumVerticalDirectionalPair p
    have hE := congrArg (fun L : PendulumPhaseModel →L[ℝ] ℝ => L v) ha
    change actualPendulumEnergyDifferential p v = a * actualPendulumMomentumDifferential p v at hE
    change actualPendulumEnergyDifferential p v = ‖actualPendulumAmbientMetricDual p‖^2 ∧
      actualPendulumMomentumDifferential p v = nativeAngularMomentum p at hd
    rw [hd.1,hd.2,nativeAngularMomentum_eq_zero_on_axis p hp,mul_zero] at hE
    have hw : actualPendulumAmbientMetricDual p = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hE)
    exact hα ((actualPendulumAmbientMetricDual_eq_zero_iff p).mp hw)
  · intro hα hi
    have hn : ¬ ActualPendulumDifferentialsDependent p := fun h => h hi
    exact ((actualPendulumDifferentials_independent_iff p).mp hn).1
      (actualPolarMomentumDifferential_zero_of_zero_covector p hp hα)

theorem actualPolarDependence_iff_zero_point (p : Phase) (hp : horizontal p.proj.val = 0) :
    ActualPendulumDifferentialsDependent p ↔ p = actualPendulumZeroCovector p.proj := by
  rw [actualPolarDependence_iff_zero_covector p hp]
  constructor
  · intro h
    exact Bundle.TotalSpace.ext rfl (heq_of_eq h)
  · intro h
    exact congrArg (fun q : Phase => (show DualModel from q.snd)) h

theorem actualPendulumDifferentials_both_zero_iff (p : Phase) :
    actualPendulumEnergyDifferential p = 0 ∧ actualPendulumMomentumDifferential p = 0 ↔
      p = actualPendulumZeroCovector northPole ∨ p = actualPendulumZeroCovector southPole := by
  constructor
  · rintro ⟨_,hJ⟩
    have hp : horizontal p.proj.val = 0 := by
      by_contra h
      exact (actualNonpolarMomentumDifferential_ne_zero p h) hJ
    have ha : (show DualModel from p.snd) = 0 := by
      by_contra h
      exact (actualPolarMomentumDifferential_ne_zero p hp h) hJ
    have he := (actualPolarDependence_iff_zero_point p hp).mp
      ((actualPolarDependence_iff_zero_covector p hp).mpr ha)
    rcases (axial_is_north_or_south p.proj).mp hp with hn|hs
    · exact Or.inl (he.trans (congrArg actualPendulumZeroCovector hn))
    · exact Or.inr (he.trans (congrArg actualPendulumZeroCovector hs))
  · rintro (rfl|rfl)
    · exact ⟨actualPolarEnergyDifferential_zero_of_zero_covector _ northPole_horizontal rfl,
        actualPolarMomentumDifferential_zero_of_zero_covector _ northPole_horizontal rfl⟩
    · exact ⟨actualPolarEnergyDifferential_zero_of_zero_covector _ southPole_horizontal rfl,
        actualPolarMomentumDifferential_zero_of_zero_covector _ southPole_horizontal rfl⟩

theorem actualSouthPole_single_dependence_point (p : Phase) :
    (p.proj = southPole ∧ ActualPendulumDifferentialsDependent p) ↔ p = actualPendulumZeroCovector southPole := by
  constructor
  · rintro ⟨hP,hD⟩
    have hz : horizontal p.proj.val = 0 := by rw [hP,southPole_horizontal]
    exact ((actualPolarDependence_iff_zero_point p hz).mp hD).trans (congrArg actualPendulumZeroCovector hP)
  · rintro rfl
    exact ⟨rfl,(actualPolarDependence_iff_zero_covector _ southPole_horizontal).mpr rfl⟩

theorem actualSouthPole_is_southern_but_only_one (p : Phase) :
    axialHeight southPole < 0 ∧
      ((p.proj = southPole ∧ ActualPendulumDifferentialsDependent p) ↔
        p = actualPendulumZeroCovector southPole) :=
  ⟨by change (-1 : ℝ) < 0; norm_num,actualSouthPole_single_dependence_point p⟩

theorem actualOriginalPendulumDependenceLocus (p : Phase) :
    ActualPendulumDifferentialsDependent p ↔
      p = actualPendulumZeroCovector northPole ∨ p = actualPendulumZeroCovector southPole ∨
      ∃ q : AxialBand, axialHeight q.val < 0 ∧
        (p = actualSouthernPositiveDependencePoint q ∨ p = actualSouthernNegativeDependencePoint q) := by
  constructor
  · intro h
    by_cases hA : horizontal p.proj.val = 0
    · have hZ := (actualPolarDependence_iff_zero_point p hA).mp h
      rcases (axial_is_north_or_south p.proj).mp hA with hn|hs
      · exact Or.inl (hZ.trans (congrArg actualPendulumZeroCovector hn))
      · exact Or.inr (Or.inl (hZ.trans (congrArg actualPendulumZeroCovector hs)))
    · let q : AxialBand := ⟨p.proj,hA⟩
      have hS : axialHeight q.val < 0 := by
        by_contra! hn
        exact actualNoNonpolarDependenceOutsideSouth q hn p rfl h
      exact Or.inr (Or.inr ⟨q,hS,(actualSouthernDependencePoints_exact q hS p).mp ⟨rfl,h⟩⟩)
  · rintro (rfl|rfl|⟨q,hq,hP⟩)
    · exact (actualPolarDependence_iff_zero_covector _ northPole_horizontal).mpr rfl
    · exact (actualPolarDependence_iff_zero_covector _ southPole_horizontal).mpr rfl
    · exact ((actualSouthernDependencePoints_exact q hq p).mpr hP).2

#print axioms actualPolarDependence_iff_zero_covector
#print axioms actualPendulumDifferentials_both_zero_iff
#print axioms actualSouthPole_is_southern_but_only_one
#print axioms actualOriginalPendulumDependenceLocus
end CannasHarness.Smooth.Ch24HW18
