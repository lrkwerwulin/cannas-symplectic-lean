import CannasHarness.Chapter24ActualSO3AngularRadiusRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3AngularRadiusRegular

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

theorem literal_physical_radial_direction_and_regular_shifted_level
    (x : Position) (hx : x ≠ 0) (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    (show ℝ from mfderiv IC 𝓘(ℝ,ℝ)
      (fun q => inner ℝ (actualNativeAngularMomentum q) (actualNativeAngularMomentum q))
      q ((q.proj,(0 : Cov)) : W)) =
      2 * inner ℝ (actualNativeAngularMomentum q) (actualNativeAngularMomentum q) ∧
    RightInverse
      (fun c : ℝ => c • (((2 * inner ℝ (actualNativeAngularMomentum q)
        (actualNativeAngularMomentum q))⁻¹ : ℝ) • ((q.proj,(0 : Cov)) : W)))
      (actualAngularRadiusDifferential q) := by
  exact ⟨actualAngularRadiusDifferential_radial q,
    actualAngularRadiusNormal_rightInverse q (actualAngularRadiusSquare_pos_of_shift_zero hx q p hz)⟩

#print axioms literal_physical_radial_direction_and_regular_shifted_level
end AuditCannasCh24ActualSO3AngularRadiusRegular
