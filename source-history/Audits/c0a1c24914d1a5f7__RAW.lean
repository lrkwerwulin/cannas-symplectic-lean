import CannasHarness.HW03ActualNativeCotangentEulerPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.HW03ActualCotangentEuler
open CannasHarness.Smooth.Ch18ActualCotangentLift
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "IT" => ModelWithCorners.prod IC 𝓘(ℝ,Phase E)
local notation "IS" => ModelWithCorners.prod IR IC

theorem raw_hw03_original_all_time_exponential_clock :
    ContMDiff IS IC ∞ (fun u : ℝ × CR => nativeEulerStretch u.1 u.2) ∧
      (∀ t : ℝ, ∃ F : CR ≃ₘ⟮IC,IC⟯ CR, ∀ z : CR,
        F z = nativeEulerStretch t z ∧
        (F z).proj = z.proj ∧
        let p : Fiber E := z.snd
        @Eq (Fiber E) (F z).snd (Real.exp t • p)) ∧
      (∀ z : CR, nativeEulerStretch 0 z = z) ∧
      (∀ (s t : ℝ) (z : CR),
        nativeEulerStretch (s+t) z = nativeEulerStretch s (nativeEulerStretch t z)) := by
  refine ⟨nativeEulerStretch_joint_smooth,?_,nativeEulerStretch_zero,nativeEulerStretch_add⟩
  intro t
  exact ⟨nativeEulerStretchDiffeomorph t, fun z => ⟨rfl,rfl,rfl⟩⟩

theorem raw_hw03_true_smooth_euler_solves_actual_ode_and_has_printed_sign :
    ∃ X : (z : CR) → TangentSpace IC z,
      ContMDiff IC IT ∞ (fun z => (TotalSpace.mk' (Phase E) z (X z) : TangentBundle IC CR)) ∧
      (∀ (t : ℝ) (z : CR),
        mfderiv IR IC (fun s : ℝ => nativeEulerStretch s z) t (1 : ℝ) =
          X (nativeEulerStretch t z)) ∧
      ∀ (a : M) (z : CR), z.proj ∈ (chartAt E a).source →
        let D := mfderiv IC IP (cotExtChart a) z
        D (X z) = (0,(cotExtChart a z).2) ∧
        ∀ v : TangentSpace IC z,
          (D v).2 (D (X z)).1 - (D (X z)).2 (D v).1 =
            -nativeCotangentClockTautological z v :=
  ⟨nativeCotangentEulerVector,nativeCotangentEulerSection_smooth,
    fun t z => nativeEulerStretch_velocity z t,
    fun a z hz => ⟨nativeCotangentEulerVector_in_chart a z hz,
      fun v => nativeCotangentEulerVector_contraction a z hz v⟩⟩

theorem raw_hw03_intrinsic_alpha_scales_on_an_actual_tangent
    (t : ℝ) (z : CR) (v : TangentSpace IC z) :
    let S : CR → CR := nativeEulerStretch t
    let a : ℝ := z.snd (mfderiv IC IE (fun u : CR => u.proj) z v)
    @Eq ℝ ((S z).snd (mfderiv IC IE (fun u : CR => u.proj) (S z)
      (mfderiv IC IC S z v))) (Real.exp t * a) :=
  congrArg (fun L : Phase E →L[ℝ] ℝ => L v) (nativeEulerStretch_alpha_scale t z)

theorem raw_hw03_same_true_canonical_tensor_scales
    (t : ℝ) (a : M) (z : CR) (hz : z.proj ∈ (chartAt E a).source)
    (u v : TangentSpace IC z) :
    let S : CR → CR := nativeEulerStretch t
    let L := mfderiv IC IC S z
    let D0 := mfderiv IC IP (cotExtChart a) z
    let D1 := mfderiv IC IP (cotExtChart a) (S z)
    (D1 (L v)).2 (D1 (L u)).1 - (D1 (L u)).2 (D1 (L v)).1 =
      Real.exp t * ((D0 v).2 (D0 u).1 - (D0 u).2 (D0 v).1) :=
  nativeEulerStretch_canonical_scale_in_chart t a z hz u v

#print axioms raw_hw03_original_all_time_exponential_clock
#print axioms raw_hw03_true_smooth_euler_solves_actual_ode_and_has_printed_sign
#print axioms raw_hw03_intrinsic_alpha_scales_on_an_actual_tangent
#print axioms raw_hw03_same_true_canonical_tensor_scales
