import CannasHarness.Chapter24ActualHW18PolarDependenceClassification
import CannasHarness.Chapter24ActualHW18SouthernOppositeMotions

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle Topology
open CannasHarness.Smooth.Ch24HW18

namespace CannasHW18Exercise4OriginalGate

local instance rawFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem only_both_zero_at_actual_north_and_south_zero_covectors (p : Phase) :
    (mfderiv IP JR actualSphericalPendulumEnergy p = 0 ∧ mfderiv IP JR nativeAngularMomentum p = 0) ↔
      p = Bundle.TotalSpace.mk' DualModel northPole 0 ∨
      p = Bundle.TotalSpace.mk' DualModel southPole 0 :=
  actualPendulumDifferentials_both_zero_iff p

theorem actual_polar_ambient_dependence_iff_zero (p : Phase) (hp : horizontal p.proj.val = 0) :
    (¬ LinearIndependent ℝ (![mfderiv IP JR actualSphericalPendulumEnergy p,mfderiv IP JR nativeAngularMomentum p] :
      Fin 2 → PendulumPhaseModel →L[ℝ] ℝ)) ↔ (show DualModel from p.snd) = 0 :=
  actualPolarDependence_iff_zero_covector p hp

theorem the_south_pole_is_the_printed_exception (p : Phase) :
    axialHeight southPole < 0 ∧
    (p.proj = southPole ∧ ¬ LinearIndependent ℝ
      (![mfderiv IP JR actualSphericalPendulumEnergy p,mfderiv IP JR nativeAngularMomentum p] :
        Fin 2 → PendulumPhaseModel →L[ℝ] ℝ) ↔ p = Bundle.TotalSpace.mk' DualModel southPole 0) :=
  actualSouthPole_is_southern_but_only_one p

theorem exact_two_genuine_punctured_southern_covectors (q : AxialBand) (hq : axialHeight q.val < 0) :
    ∃ p₁ p₂ : Phase, p₁ ≠ p₂ ∧ p₁.proj = q.val ∧ p₂.proj = q.val ∧
      (show DualModel from p₂.snd) = -(show DualModel from p₁.snd) ∧
      ∀ p : Phase, (p.proj = q.val ∧ ¬ LinearIndependent ℝ
        (![mfderiv IP JR actualSphericalPendulumEnergy p,mfderiv IP JR nativeAngularMomentum p] :
          Fin 2 → PendulumPhaseModel →L[ℝ] ℝ)) ↔ p = p₁ ∨ p = p₂ :=
  ⟨actualSouthernPositiveDependencePoint q,actualSouthernNegativeDependencePoint q,
    actualSouthernDependencePoints_distinct q hq,actualAxialCovector_base q _ _,
    actualAxialCovector_base q _ _,actualSouthernDependencePoints_opposite q,
    actualSouthernDependencePoints_exact q hq⟩

theorem neither_an_uncovered_zero_momentum_belt_nor_northern_extra_fibres (p : Phase) :
    (¬ LinearIndependent ℝ (![mfderiv IP JR actualSphericalPendulumEnergy p,mfderiv IP JR nativeAngularMomentum p] :
      Fin 2 → PendulumPhaseModel →L[ℝ] ℝ)) ↔
      p = Bundle.TotalSpace.mk' DualModel northPole 0 ∨
      p = Bundle.TotalSpace.mk' DualModel southPole 0 ∨
      ∃ q : AxialBand, axialHeight q.val < 0 ∧
        (p = actualSouthernPositiveDependencePoint q ∨ p = actualSouthernNegativeDependencePoint q) :=
  actualOriginalPendulumDependenceLocus p

theorem actual_two_horizontal_H_and_rescaled_J_motions (q : AxialBand) (hq : axialHeight q.val < 0) :
    let P := actualSouthernPositiveMotion q hq
    let M := actualSouthernNegativeMotion q hq
    P 0 = actualSouthernPositiveDependencePoint q ∧ M 0 = actualSouthernNegativeDependencePoint q ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn P univ ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn M univ ∧
    (∀ t, ActualPendulumDifferentialsDependent (P t)) ∧
    (∀ t, ActualPendulumDifferentialsDependent (M t)) ∧
    (∀ t, (M t).proj = (P (-t)).proj) ∧
    range (fun t => (P t).proj) = {x : Sphere | axialHeight x = axialHeight q.val} ∧
    range (fun t => (M t).proj) = {x : Sphere | axialHeight x = axialHeight q.val} ∧
    ∃ a > (0 : ℝ), ∃ JP JM : ℝ → Phase,
      (∀ t, MDifferentiableAt JR IP JP t ∧
        IsActualSphericalPendulumMomentumVector (JP t) (mfderiv JR IP JP t (1 : ℝ))) ∧
      (∀ t, MDifferentiableAt JR IP JM t ∧
        IsActualSphericalPendulumMomentumVector (JM t) (mfderiv JR IP JM t (1 : ℝ))) ∧
      ∀ t, P t = JP (t*a) ∧ M t = JM (-(t*a)) := by
  obtain ⟨hP,hM,h1,h2,h3,h4⟩ := actualSouthernMotions_original_and_dependent q hq
  obtain ⟨hr,h5,h6⟩ := actualSouthernMotions_reverse_same_latitude q hq
  obtain ⟨ha,hj₁,hj₂,hj₃⟩ := actualSouthernMotions_are_reparametrized_native_momentum_flows q hq
  exact ⟨hP,hM,h1,h2,h3,h4,hr,h5,h6,⟨_,ha,_,_,hj₁,hj₂,hj₃⟩⟩

#print axioms only_both_zero_at_actual_north_and_south_zero_covectors
#print axioms actual_polar_ambient_dependence_iff_zero
#print axioms the_south_pole_is_the_printed_exception
#print axioms exact_two_genuine_punctured_southern_covectors
#print axioms neither_an_uncovered_zero_momentum_belt_nor_northern_extra_fibres
#print axioms actual_two_horizontal_H_and_rescaled_J_motions
end CannasHW18Exercise4OriginalGate
