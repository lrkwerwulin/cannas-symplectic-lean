import CannasHarness.Chapter24ActualSO3NativeShiftGaugeLocalSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3NativeShiftGaugeLocalSmooth

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftLevelInclusion
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeLocalSmooth

local instance rawLevelKernelNormed (q : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel q) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential q).ker
local instance rawLevelKernelSpace (q : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel q) :=
  Submodule.normedSpace (actualAngularRadiusDifferential q).ker

theorem literal_actual_radial_pair_smooth_in_every_available_shifted_level_slice
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    ContDiffOn ℝ ∞ (fun k : ActualAngularRadiusKernel q =>
      let z := (actualShiftedSliceInclusion A B g k).1
      (‖z.proj‖, z.snd (‖z.proj‖⁻¹ • z.proj))) (actualShiftedSliceWindow A B g) :=
  actualShiftGaugeSliceRadialPair_smooth A B g hr

theorem literal_fixed_gauge_has_smooth_coordinates_in_exact_shifted_level_windows
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    let S (t : ℝ × ℝ) : ActualShiftSpace x :=
      (phaseRieszPack (t.1 • actualShiftGaugeFixedU hx,
        t.2 • actualShiftGaugeFixedU hx + (‖x‖ / t.1) • actualShiftGaugeFixedV hx),actualOrbitBase x)
    let N := actualNativeShiftedZeroChart A B g
    let D : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ S t ∈ N.source}
    let c (t : ℝ × ℝ) : ActualAngularRadiusKernel q := (N (S t)).1.2
    IsOpen D ∧ ContDiffOn ℝ ∞ c D ∧ ∀ t ∈ D,
      c t ∈ actualShiftedSliceWindow A B g ∧ actualShiftedSliceInclusion A B g (c t) = S t := by
  refine ⟨actualShiftGaugeSectionSliceDomain_open A B g,
    actualShiftGaugeSectionSliceCoordinate_smooth A B g,?_⟩
  intro t ht
  exact actualShiftGaugeSectionSliceCoordinate_inverse A B g hr t ht

#print axioms literal_actual_radial_pair_smooth_in_every_available_shifted_level_slice
#print axioms literal_fixed_gauge_has_smooth_coordinates_in_exact_shifted_level_windows

end AuditCannasCh24ActualSO3NativeShiftGaugeLocalSmooth
