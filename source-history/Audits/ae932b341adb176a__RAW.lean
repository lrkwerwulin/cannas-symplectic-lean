import CannasHarness.Chapter18ActualNativeCotangentClockHamiltonian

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
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- Reconstruct the actual native section from the supplied base
clock, not from a supplied smooth section. -/
theorem raw_original_zero_clock_produces_smooth_base_tangent (A : AT)
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hM : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a) :
    ∃ X : (m : M) → TangentSpace IE m,
      (∀ m, X m = mfderiv IR IE (fun t : ℝ => A.physical (t,m)) 0 (1 : ℝ)) ∧
      ContMDiff IE IT ∞ (fun m => TotalSpace.mk' E m (X m)) ∧
      ∀ a m : M, m ∈ (chartAt E a).source →
        mfderiv IE IE (chartAt E a) m (X m) = A.generator a (chartAt E a m) :=
  ⟨nativeBaseClockGenerator A,fun _ => rfl,
    nativeBaseClockGeneratorSection_smooth A ⟨h₀,hM⟩,
    fun a _ hm => nativeBaseClockGenerator_chart A ⟨h₀,hM⟩ a hm⟩

theorem raw_original_native_H_is_global_evaluation_and_true_chart
    (A : AT) (Z : ActualNativeClockZero A) :
    ∃ H : CR → ℝ, ContMDiff IC IR ∞ H ∧
      (∀ z, H z = z.snd (mfderiv IR IE
        (fun t : ℝ => A.physical (t,z.proj)) 0 (1 : ℝ))) ∧
      ∀ (a : M) (z : CR), z.proj ∈ (chartAt E a).source →
        H z = (cotExtChart a z).2 (A.generator a (cotExtChart a z).1) :=
  ⟨nativeCotangentClockHamiltonian A,nativeCotangentClockHamiltonian_smooth A Z,
    fun _ => rfl, fun a z hz => nativeCotangentClockHamiltonian_in_chart A Z a z hz⟩

theorem raw_original_native_H_actual_derivative_positive_pairing
    (A : AT) (Z : ActualNativeClockZero A) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    let w := cotExtChart a z
    let V := mfderiv IC IP (cotExtChart a) z v
    mfderiv IC IR (fun q : CR => q.snd (mfderiv IR IE
      (fun t : ℝ => A.physical (t,q.proj)) 0 (1 : ℝ))) z v =
      V.2 (A.generator a w.1) + w.2 (fderiv ℝ (A.generator a) w.1 V.1) := by
  change mfderiv IC IR (nativeCotangentClockHamiltonian A) z v = _
  rw [nativeCotangentClockHamiltonian_mfderiv_signed_chart A Z a z hz v]
  simp [bookCanonical,bookLiftVector,sub_neg_eq_add]

#print axioms raw_original_zero_clock_produces_smooth_base_tangent
#print axioms raw_original_native_H_is_global_evaluation_and_true_chart
#print axioms raw_original_native_H_actual_derivative_positive_pairing
