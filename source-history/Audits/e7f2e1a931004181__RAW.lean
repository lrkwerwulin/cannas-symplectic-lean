import CannasHarness.Chapter18ActualNativeCotangentLiftVectorSection

set_option autoImplicit false
set_option warningAsError true
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IT" => ModelWithCorners.prod IC 𝓘(ℝ,Phase E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- Test any real-time representative against the literal same fitted
clock at the actually permitted times, not an assumed flow map. -/
theorem raw_actual_native_germ_determines_lifted_zero_velocity
    (A : AT) (Z : ActualNativeClockZero A) (z : CR) (p : ℝ → CR)
    (hp : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ h : (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)),
        p t = nativeCotangentFittedClock A ⟨(t,z),h⟩) :
    p 0 = z ∧ ContMDiffAt IR IC ∞ p 0 ∧
      (mfderiv IR IC p 0 (1 : ℝ) : Phase E) = nativeCotangentClockLiftVector A z := by
  apply nativeCotangentFittedTimeZeroGerm_velocity A Z z
  filter_upwards [hp] with t ht
  obtain ⟨h,he⟩ := ht
  exact ⟨⟨t,h⟩,rfl,he⟩

theorem raw_original_native_lift_is_smooth_and_actual_tautological_pairing
    (A : AT) (Z : ActualNativeClockZero A) :
    ∃ Xs : (z : CR) → TangentSpace IC z,
      ContMDiff IC IT ∞ (fun z => TotalSpace.mk' (Phase E) z (Xs z)) ∧
      ∀ z : CR,
        (0 : ℝ) ∈ (nativeCotangentFittedTimeSource A z : Set ℝ) ∧
        mfderiv IC IE (fun q : CR => q.proj) z (Xs z) = nativeBaseClockGenerator A z.proj ∧
        z.snd (mfderiv IC IE (fun q : CR => q.proj) z (Xs z)) =
          nativeCotangentClockHamiltonian A z :=
  ⟨nativeCotangentClockLiftVector A,nativeCotangentClockLiftVectorSection_smooth A Z,
    fun z => ⟨nativeCotangentFittedTimeSource_contains_zero A Z z,
      nativeCotangentClockLiftVector_actual_projection A Z z,
      nativeCotangentClockTautological_lift_pairing A Z z⟩⟩

theorem raw_original_intrinsic_lift_signed_true_chart
    (A : AT) (Z : ActualNativeClockZero A) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    let D := mfderiv IC IP (cotExtChart a) z
    let W := D (nativeCotangentClockLiftVector A z)
    let V := D v
    V.2 W.1 - W.2 V.1 = mfderiv IC IR (nativeCotangentClockHamiltonian A) z v :=
  nativeCotangentClockLiftVector_signed_chart_pairing A Z a z hz v

#print axioms raw_actual_native_germ_determines_lifted_zero_velocity
#print axioms raw_original_native_lift_is_smooth_and_actual_tautological_pairing
#print axioms raw_original_intrinsic_lift_signed_true_chart
