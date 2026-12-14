import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3CotangentExterior
import CannasHarness.Chapter22ActualSO3NativeFreeKinetic
import CannasHarness.Chapter22ActualSO3NativeFreeFlow
import CannasHarness.Chapter22ActualSO3NativeFreeFlowPullback

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter22ActualSO3NativeFreeFlowPullbackRaw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeFreeKinetic Chapter22ActualSO3NativeFreeFlow
  Chapter22ActualSO3NativeFreeFlowPullback
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))

theorem raw_literal_minus_exterior_is_preserved (m t : ℝ) (q : NativeCotangent) :
    (-nativeTautologicalExterior (actualFreeFlow m t q)).compContinuousLinearMap
      (mfderiv IT IT (actualFreeFlow m t) q) = -nativeTautologicalExterior q :=
  actualFreeFlow_canonical_pullback m t q

theorem raw_literal_alpha_signed_energy_change (m t : ℝ) (q : NativeCotangent) :
    let dK : TangentSpace IT q →L[ℝ] ℝ :=
      mfderiv IT IR (fun p : NativeCotangent => (2*m)⁻¹ * p.snd (rieszVector p.snd)) q
    (nativeTautological (actualFreeFlow m t q)).comp
        (mfderiv IT IT (actualFreeFlow m t) q) = nativeTautological q + t • dK :=
  actualFreeFlow_tautological_pullback m t q

#print axioms raw_literal_minus_exterior_is_preserved
#print axioms raw_literal_alpha_signed_energy_change
end CannasHarness.Chapter22ActualSO3NativeFreeFlowPullbackRaw
