import CannasHarness.Chapter18ActualNativeCotangentTrajectoryEnergy

set_option autoImplicit false
set_option warningAsError true
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- Quantify a representative of the literal covered fit, at an
arbitrary already admitted time, and verify the actual midpoint
derivative at the same current stock cotangent point. -/
theorem raw_actual_fitted_native_trajectory_interior_velocity
    (A : AT) (Z : ActualNativeClockZero A) (B : NativeCoveredBaseClockLaw A)
    (z : CR) (s : ℝ) (hs : (s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (p : ℝ → CR)
    (hp : ∀ᶠ t in 𝓝 s, ∃ h : (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)),
      p t = nativeCotangentFittedClock A ⟨(t,z),h⟩) :
    p s = nativeCotangentFittedClock A ⟨(s,z),hs⟩ ∧
      ContMDiffAt IR IC ∞ p s ∧
      (mfderiv IR IC p s (1 : ℝ) : Phase E) =
        nativeCotangentClockLiftVector A (nativeCotangentFittedClock A ⟨(s,z),hs⟩) := by
  apply nativeCotangentFittedTimeGerm_velocity A Z B z ⟨s,hs⟩
  filter_upwards [hp] with t ht
  obtain ⟨h,he⟩ := ht
  exact ⟨⟨t,h⟩,rfl,he⟩

theorem raw_actual_evaluated_H_derivative_zero_on_fitted_trajectory
    (A : AT) (Z : ActualNativeClockZero A) (B : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) (p : ℝ → CR)
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    HasDerivAt (fun t : ℝ => (p t).snd (nativeBaseClockGenerator A (p t).proj)) 0 s.val :=
  nativeCotangentFittedTimeGerm_energy_hasDerivAt_zero A Z B z s hp

theorem raw_actual_fitted_energy_locally_constant_on_true_subtype
    (A : AT) (Z : ActualNativeClockZero A) (B : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) :
    ∀ᶠ t in 𝓝 s,
      nativeCotangentClockHamiltonian A (nativeCotangentFittedClock A ⟨(t.val,z),t.property⟩) =
      nativeCotangentClockHamiltonian A (nativeCotangentFittedClock A ⟨(s.val,z),s.property⟩) :=
  (nativeCotangentFittedEnergy_locally_constant A Z B z).eventually_eq s

/-- A closed interval has constant H only with all its times in the
genuine covered domain. This test does not fill a missing time. -/
theorem raw_actual_fitted_energy_const_on_covered_closed_interval
    (A : AT) (Z : ActualNativeClockZero A) (B : NativeCoveredBaseClockLaw A)
    (z : CR) (a b : ℝ) (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (t : ℝ) (ht : t ∈ Icc a b) :
    nativeCotangentClockHamiltonian A (nativeCotangentFittedClock A ⟨(t,z),hU t ht⟩) =
      nativeCotangentClockHamiltonian A
        (nativeCotangentFittedClock A ⟨(a,z),hU a (left_mem_Icc.mpr hab)⟩) :=
  nativeCotangentFittedEnergy_constant_on_preconnected A Z B z
    (convex_Icc a b).isPreconnected hU ht (left_mem_Icc.mpr hab)

#print axioms raw_actual_fitted_native_trajectory_interior_velocity
#print axioms raw_actual_evaluated_H_derivative_zero_on_fitted_trajectory
#print axioms raw_actual_fitted_energy_locally_constant_on_true_subtype
#print axioms raw_actual_fitted_energy_const_on_covered_closed_interval
