import CannasHarness.Chapter24ActualSO3ShiftedZeroChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3ShiftedZeroChart
open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior Chapter22ActualSO3NativeAngular
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3ShiftedZeroChart

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_smooth_zero_shear_for_original_orbit_product
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    let V := W × OrthogonalPlane x
    let I := 𝓘(ℝ,V)
    let m : W → Position := fun z =>
      rotationCLM g⁻¹ (actualNativeAngularMomentum (cotPack z))
    ∃ e : Diffeomorph I I V V ∞,
      (∀ u : V, e u = (u.1,u.2 - axialPlaneProjection x hx (m u.1))) ∧
      e '' {u : V | u.2 ∈ A.coordinates ∧
        actualNativeShiftMoment (cotPack u.1,(rotatedNativeOrbitChart A g).symm u.2) = 0} =
        {z : W | m z ∈ axialSphereWindow x hx A.coordinates ∧ inner ℝ (m z) (m z) = inner ℝ x x}
          ×ˢ ({0} : Set (OrthogonalPlane x)) := by
  dsimp only
  exact ⟨actualShiftZeroChartShear x hx g,fun _ => rfl,
    actualShiftZero_shear_image_true_level A g⟩

#print axioms literal_smooth_zero_shear_for_original_orbit_product
end AuditCannasCh24ActualSO3ShiftedZeroChart
