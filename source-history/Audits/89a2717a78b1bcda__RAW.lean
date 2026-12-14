import CannasHarness.HW03ActualNativeCotangentZeroAndBaseDescent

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
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)

def rawZeroLiteralNativeAlpha (G : DF) : Prop :=
  ∀ (z : CR) (v : TangentSpace IC z),
    @Eq ℝ ((G z).snd (mfderiv IC IE (fun u : CR => u.proj) (G z) (mfderiv IC IC G z v)))
      (z.snd (mfderiv IC IE (fun u : CR => u.proj) z v))

private theorem rawZeroLiteralNativeAlpha_agrees (G : DF) (h : rawZeroLiteralNativeAlpha G) :
    NativeEulerPreservesTautological G := by
  intro z
  ext v
  exact h z v

theorem raw_original_actual_zero_section_in_both_directions [FiniteDimensional ℝ E]
    (G : DF) (h : rawZeroLiteralNativeAlpha G) (x : M) :
    G (zeroCot (E := E) x) = (⟨(G (zeroCot (E := E) x)).proj,0⟩ : CR) ∧
      G.symm (zeroCot (E := E) x) =
        (⟨(G.symm (zeroCot (E := E) x)).proj,0⟩ : CR) :=
  ⟨nativeEuler_preserves_zeroCot G (rawZeroLiteralNativeAlpha_agrees G h) x,
    nativeEuler_symm_preserves_zeroCot G (rawZeroLiteralNativeAlpha_agrees G h) x⟩

theorem raw_original_zero_scalar_actual_fiber_formula [FiniteDimensional ℝ E] [T2Space M]
    (G : DF) (h : rawZeroLiteralNativeAlpha G) (z : CR) :
    let p : Fiber E := z.snd
    let q : Fiber E := (G z).snd
    G (⟨z.proj, (0 : ℝ) • p⟩ : CR) =
      (⟨(G z).proj, (0 : ℝ) • q⟩ : CR) :=
  nativeEulerFiberScale_commutes_zero G (rawZeroLiteralNativeAlpha_agrees G h) z

theorem raw_original_actual_base_diffeomorphism_descends_and_has_true_inverse
    [FiniteDimensional ℝ E] [T2Space M] (G : DF) (h : rawZeroLiteralNativeAlpha G) :
    ∃ f : M ≃ₘ⟮IE,IE⟯ M,
      (∀ z : CR, f z.proj = (G z).proj) ∧
      (∀ x : M, f x = (G (zeroCot (E := E) x)).proj ∧
        f.symm x = (G.symm (zeroCot (E := E) x)).proj) :=
  ⟨nativeEulerBaseDownDiffeomorph G (rawZeroLiteralNativeAlpha_agrees G h),
    nativeEulerBaseDown_projection G (rawZeroLiteralNativeAlpha_agrees G h),
    fun _ => ⟨rfl,rfl⟩⟩

#print axioms raw_original_actual_zero_section_in_both_directions
#print axioms raw_original_zero_scalar_actual_fiber_formula
#print axioms raw_original_actual_base_diffeomorphism_descends_and_has_true_inverse
