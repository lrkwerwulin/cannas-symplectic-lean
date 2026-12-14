import CannasHarness.Chapter22ActualSO3CotangentLift
import CannasHarness.Chapter22ActualSO3CotangentExterior
import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3NativeCotangentComoment
import CannasHarness.Chapter22ActualSO3NativeFreeKinetic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Chapter22ActualSO3NativeFreeKineticRaw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeCotangentComoment Chapter22ActualSO3NativeFreeKinetic
open Chapter22ActualSO3GramIdentityChart (Skew)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_literal_free_kinetic_and_rotation (m : ℝ) (g : SO3) (q : NativeCotangent) :
    (2*m)⁻¹ * (nativeCotangentRotation g q).snd
        (rieszVector (nativeCotangentRotation g q).snd) =
      (2*m)⁻¹ * q.snd (rieszVector q.snd) :=
  congrFun (actualFreeKinetic_pullback m g) q

theorem raw_literal_native_energy_angular_covectors (m : ℝ) (A : Skew)
    (q : NativeCotangent) :
    (-nativeTautologicalExterior q)
      ![actualNativeCanonicalContraction.symm
          (mfderiv IT IR (actualNativeSO3Comoment A) q),
        actualNativeCanonicalContraction.symm
          (mfderiv IT IR (fun p : NativeCotangent => (2*m)⁻¹ * p.snd (rieszVector p.snd)) q)] =
      0 := (actualFreeKinetic_commutes_with_comoment m A q).2

#print axioms raw_literal_free_kinetic_and_rotation
#print axioms raw_literal_native_energy_angular_covectors
end CannasHarness.Chapter22ActualSO3NativeFreeKineticRaw
