import CannasHarness.HW03ActualNativeCotangentEulerClockCommutes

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
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)

theorem raw_actual_normalized_euler_path_and_all_time_uniqueness
    (p : ℝ → CR) (hp : ContMDiff IR IC ∞ p)
    (hV : ∀ t : ℝ,
      mfderiv IR IC p t (1 : ℝ) =
        mfderiv IR IC (fun s : ℝ => nativeEulerStretch s (p t)) 0 (1 : ℝ)) :
    IsLocallyConstant (fun t : ℝ => nativeEulerStretch (-t) (p t)) ∧
    ∀ t : ℝ, p t = nativeEulerStretch t (p 0) :=
  ⟨nativeEulerPathReset_locallyConstant p hp hV, nativeEulerPath_unique_all_time p hp hV⟩

def rawClockNativeAlpha (G : DF) : Prop :=
  ∀ (z : CR) (v : TangentSpace IC z),
    @Eq ℝ ((G z).snd (mfderiv IC IE (fun u : CR => u.proj) (G z) (mfderiv IC IC G z v)))
      (z.snd (mfderiv IC IE (fun u : CR => u.proj) z v))

private theorem rawClockNativeAlpha_is_literal (G : DF) (h : rawClockNativeAlpha G) :
    NativeEulerPreservesTautological G := by
  intro z
  ext v
  exact h z v

theorem raw_actual_alpha_diffeomorphism_commutes_at_every_real_exponential_time
    [FiniteDimensional ℝ E] (G : DF) (h : rawClockNativeAlpha G) (z : CR) (t : ℝ) :
    let v : Fiber E := z.snd
    let w : Fiber E := (G z).snd
    G (⟨z.proj, Real.exp t • v⟩ : CR) = (⟨(G z).proj, Real.exp t • w⟩ : CR) :=
  nativeEulerStretch_commutes_of_alpha G (rawClockNativeAlpha_is_literal G h) z t

theorem raw_original_true_fiber_formula_for_each_strictly_positive_scalar
    [FiniteDimensional ℝ E] (G : DF) (h : rawClockNativeAlpha G)
    (r : ℝ) (hr : 0 < r) (z : CR) :
    let v : Fiber E := z.snd
    let w : Fiber E := (G z).snd
    G (⟨z.proj,r • v⟩ : CR) = (⟨(G z).proj,r • w⟩ : CR) :=
  nativeEulerFiberScale_commutes_positive G (rawClockNativeAlpha_is_literal G h) r hr z

#print axioms raw_actual_normalized_euler_path_and_all_time_uniqueness
#print axioms raw_actual_alpha_diffeomorphism_commutes_at_every_real_exponential_time
#print axioms raw_original_true_fiber_formula_for_each_strictly_positive_scalar
