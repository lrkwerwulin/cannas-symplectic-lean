import CannasHarness.Chapter18ActualNativeCotangentCoveredGroupLaw

set_option autoImplicit false
set_option warningAsError true
open Set Filter Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IE" => 𝓘(ℝ,E)
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- The original physical base derivative and the native cotangent
fiber are tested vectorwise, in both directions of the inverse. -/
theorem raw_fitted_cotangent_clock_inverse_of_actual_tangent (A : AT)
    (u : nativeCotangentCoveredClock A) :
    ∃ B : E →L[ℝ] E,
      (∀ v : E, B (mfderiv IE IE (fun m => A.physical (u.val.1,m)) u.val.2.proj v) = v) ∧
      (∀ v : E, mfderiv IE IE (fun m => A.physical (u.val.1,m)) u.val.2.proj (B v) = v) ∧
      ∀ v : E, (nativeCotangentFittedClock A u).snd v = u.val.2.snd (B v) := by
  obtain ⟨_,B,hL,hR,hp⟩ := nativeCotangentFittedClock_actual_dual_inverse A u
  refine ⟨B,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · exact congrArg (fun L : E →L[ℝ] E => L v) hL
  · exact congrArg (fun L : E →L[ℝ] E => L v) hR
  · exact congrArg (fun p : E →L[ℝ] ℝ => p v) hp

/-- Three closures can be witnessed by three separately quantified
original charts, with the actual base composition germ as only law. -/
theorem raw_actual_fitted_cotangent_three_chart_composition (A : AT)
    (s t : ℝ) (z : CR) (a b c : M)
    (ha : (s,z) ∈ nativeClockChartDomain A a)
    (hb : (t,nativeCotangentFittedClock A ⟨(s,z),mem_iUnion.mpr ⟨a,ha⟩⟩) ∈
      nativeClockChartDomain A b)
    (hc : (t+s,z) ∈ nativeClockChartDomain A c)
    (hFlow : (fun m : M => A.physical (t+s,m)) =ᶠ[𝓝 z.proj]
      fun m : M => A.physical (t,A.physical (s,m))) :
    nativeCotangentFittedClock A ⟨(t+s,z),mem_iUnion.mpr ⟨c,hc⟩⟩ =
    nativeCotangentFittedClock A
      ⟨(t,nativeCotangentFittedClock A ⟨(s,z),mem_iUnion.mpr ⟨a,ha⟩⟩),
        mem_iUnion.mpr ⟨b,hb⟩⟩ :=
  nativeCotangentFittedClock_add_of_germ A s t z (mem_iUnion.mpr ⟨a,ha⟩)
    (mem_iUnion.mpr ⟨b,hb⟩) (mem_iUnion.mpr ⟨c,hc⟩) hFlow

/-- A true global base composition law is a sufficient base-only input
for the marked negative-time inverse. Neither map is used outside
its own native open domain in the conclusion. -/
theorem raw_actual_covered_native_cotangent_negative_return (A : AT)
    (hF : ∀ (s t : ℝ) (m : M), A.physical (t+s,m) = A.physical (t,A.physical (s,m)))
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hMark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a)
    (s : ℝ) (z : CR)
    (hs : (s,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)))
    (hr : (-s,nativeCotangentFittedClock A ⟨(s,z),hs⟩) ∈
      (nativeCotangentCoveredClock A : Set (ℝ × CR))) :
    nativeCotangentFittedClock A ⟨(-s,nativeCotangentFittedClock A ⟨(s,z),hs⟩),hr⟩ = z :=
  nativeCotangentFittedClock_cancel_negative A (fun u v m _ _ _ => hF u v m) h₀ hMark s z hs hr

#print axioms raw_fitted_cotangent_clock_inverse_of_actual_tangent
#print axioms raw_actual_fitted_cotangent_three_chart_composition
#print axioms raw_actual_covered_native_cotangent_negative_return
