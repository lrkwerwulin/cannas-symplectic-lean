import CannasHarness.Chapter24ActualSO3AngularDualRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3AngularDualRegular

open CannasHarness Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3AngularDualRegular

theorem literal_native_angular_moment_submersion_away_from_zero
    (q : NativeCotangent) (h : actualNativeAngularMomentum q ≠ 0) :
    Surjective (mfderiv (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,NativeSkewDual)) actualSO3AngularDual q) :=
  actualAngularDualDifferential_surjective q h

#print axioms literal_native_angular_moment_submersion_away_from_zero

end AuditCannasCh24ActualSO3AngularDualRegular
