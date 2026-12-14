import CannasHarness.Chapter24ActualSO3NativeShiftRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeShiftRegular

open CannasHarness Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftRegular

/-- The raw target is the genuine signed moment on the actual original
cotangent and native coadjoint factors. Its full normal is split in the
cotangent direction alone, without a group-valued replacement factor. -/
theorem literal_native_nonzero_shift_zero_regular_and_split
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    let IC := ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
    let IO := 𝓘(ℝ,OrthogonalPlane x)
    let D : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
      mfderiv (ModelWithCorners.prod IC IO) (𝓘(ℝ,NativeSkewDual))
        (@actualNativeShiftMoment x) (q,p)
    Surjective D ∧
    (∃ J : NativeSkewDual →L[ℝ] ActualShiftTangent x,
      RightInverse J D ∧ ∀ ξ, (J ξ).2 = 0) := by
  exact ⟨actualNativeShiftMoment_zero_regular A (q,p) hz,
    actualNativeShiftDifferential_exists_supported_rightInverse A (q,p) hz⟩

#print axioms literal_native_nonzero_shift_zero_regular_and_split

end AuditCannasCh24ActualSO3NativeShiftRegular
