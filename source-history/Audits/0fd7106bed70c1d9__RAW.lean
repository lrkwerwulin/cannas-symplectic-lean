import CannasHarness.HW03ActualNativeCotangentEulerInvariant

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
local notation "DF" => (CR ≃ₘ⟮IC,IC⟯ CR)
local notation "P" => Phase E

theorem raw_original_negative_exterior_via_true_fixed_slot_derivatives
    {F : P → P} {w : P} (hF : ContDiffAt ℝ ∞ F w) (u v : P) :
    fderiv ℝ (fun q => (F q).2 (fderiv ℝ F q u).1) w v -
      fderiv ℝ (fun q => (F q).2 (fderiv ℝ F q v).1) w u =
      (fderiv ℝ F w v).2 (fderiv ℝ F w u).1 -
        (fderiv ℝ F w u).2 (fderiv ℝ F w v).1 :=
  eulerModelTautologicalPullback_negative_exterior hF u v

def rawLiteralNativeTautological (G : DF) : Prop :=
  ∀ (z : CR) (v : TangentSpace IC z),
    @Eq ℝ ((G z).snd (mfderiv IC IE (fun u : CR => u.proj) (G z) (mfderiv IC IC G z v)))
      (z.snd (mfderiv IC IE (fun u : CR => u.proj) z v))

private theorem rawLiteralNativeTautological_implies (G : DF)
    (h : rawLiteralNativeTautological G) : NativeEulerPreservesTautological G := by
  intro z
  ext v
  exact h z v

theorem raw_original_actual_alpha_alone_forces_true_canonical_pullback
    (G : DF) (h : rawLiteralNativeTautological G) (a b : M) (z : CR)
    (ha : z.proj ∈ (chartAt E a).source) (hb : (G z).proj ∈ (chartAt E b).source)
    (u v : TangentSpace IC z) :
    let A := mfderiv IC IP (cotExtChart a) z
    let B := mfderiv IC IP (cotExtChart b) (G z)
    let J := mfderiv IC IC G z
    (B (J v)).2 (B (J u)).1 - (B (J u)).2 (B (J v)).1 =
      (A v).2 (A u).1 - (A u).2 (A v).1 :=
  nativeEulerCanonical_preserved_of_alpha G (rawLiteralNativeTautological_implies G h)
    a b z ha hb u v

theorem raw_original_actual_intrinsic_euler_germ_is_invariant [FiniteDimensional ℝ E]
    (G : DF) (h : rawLiteralNativeTautological G) (z : CR) :
    mfderiv IC IC G z
      (mfderiv IR IC (fun t : ℝ => nativeEulerStretch t z) 0 (1 : ℝ)) =
      mfderiv IR IC (fun t : ℝ => nativeEulerStretch t (G z)) 0 (1 : ℝ) :=
  nativeCotangentEuler_preserved_of_alpha G (rawLiteralNativeTautological_implies G h) z

#print axioms raw_original_negative_exterior_via_true_fixed_slot_derivatives
#print axioms raw_original_actual_alpha_alone_forces_true_canonical_pullback
#print axioms raw_original_actual_intrinsic_euler_germ_is_invariant
