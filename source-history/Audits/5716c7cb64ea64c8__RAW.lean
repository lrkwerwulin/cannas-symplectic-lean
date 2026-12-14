import CannasHarness.Chapter04ActualNativeCotangentProductTwist

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology
namespace Audit.Ch04NativeCotangentProductTwist
open CannasHarness.Smooth.Ch04ActualCotangentProduct
open scoped CannasHarness.Smooth.Ch04ActualCotangentProduct
open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
local notation "TX" => NativeCot (E := E) (M := X)
local notation "TY" => NativeCot (E := F) (M := Y)
local notation "IX" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,CDual E)
local notation "IY" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,CDual F)
local notation "IQ" => ModelWithCorners.prod IX IY

theorem raw_native_factor_alpha_negates (q : TY) (u : TangentSpace IY q) :
    let R : TY ≃ₘ⟮IY,IY⟯ TY := cotangentReflection
    nativeCotangentClockTautological (R q) (mfderiv IY IY R q u) =
      -nativeCotangentClockTautological q u := nativeCotangentReflect_tautological q u

theorem raw_native_twist_actual_action_and_inverse (z : TX × TY) :
    let S : (TX × TY) ≃ₘ⟮IQ,IQ⟯ (TX × TY) := nativeCotangentProductTwist
    S z = (z.1,⟨z.2.proj,-z.2.snd⟩) ∧ S (S z) = z :=
  ⟨rfl,nativeCotangentProductTwist_involution z⟩

theorem raw_native_signed_twist_actual_pullback (a : X) (b : Y) (z : TX × TY)
    (hz : z.2.proj ∈ (chartAt F b).source) (u v : TangentSpace IQ z) :
    let S : (TX × TY) ≃ₘ⟮IQ,IQ⟯ (TX × TY) := nativeCotangentProductTwist
    let du := mfderiv IQ IQ S z u
    let dv := mfderiv IQ IQ S z v
    cotOriginalFactorCanonicalX a (S z).1 du.1 dv.1 -
        cotOriginalFactorCanonicalY b (S z).2 du.2 dv.2 =
      cotOriginalFactorCanonicalX a z.1 u.1 v.1 + cotOriginalFactorCanonicalY b z.2 u.2 v.2 :=
  nativeCotangentProductTwist_chart_signed a b z hz u v

#print axioms raw_native_factor_alpha_negates
#print axioms raw_native_twist_actual_action_and_inverse
#print axioms raw_native_signed_twist_actual_pullback
end Audit.Ch04NativeCotangentProductTwist
