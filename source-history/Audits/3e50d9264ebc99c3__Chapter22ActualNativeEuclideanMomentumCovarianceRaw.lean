import CannasHarness.Chapter22ActualNativeEuclideanMomentumCovariance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

namespace CannasHarness.Chapter22ActualNativeEuclideanMomentumCovarianceRaw
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3NativeAngular
  Chapter22ActualNativeCotangentTranslation Chapter22ActualNativeEuclideanMomentumCovariance

theorem actualActiveAndPassiveSigns (a : Position) (g : SO3) (q : NativeCotangent) :
    actualNativeAngularMomentum (actualAffineCotangentMotion a g q) =
      rotationCLM g (actualNativeAngularMomentum q) +
        bookCross a (rotationCLM g (actualMetricLinearMomentum q)) ∧
    actualAngularMomentumAbout a (actualAffineCotangentMotion a g q) =
      rotationCLM g (actualNativeAngularMomentum q) :=
  ⟨actualAffine_angularMomentum a g q,actualAngularMomentum_moved_origin a g q⟩

theorem actualAngularScalarMixingDirection (a z : Position) (g : SO3) (q : NativeCotangent) :
    actualNativeAngularMomentumComponent z (actualAffineCotangentMotion a g q) =
      actualNativeAngularMomentumComponent (rotationCLM g⁻¹ z) q +
        nativeLinearHamiltonian (bookCross z a) (actualAffineCotangentMotion a g q) :=
  actualAffine_angular_component a z g q

#print axioms actualActiveAndPassiveSigns
#print axioms actualAngularScalarMixingDirection
end CannasHarness.Chapter22ActualNativeEuclideanMomentumCovarianceRaw
