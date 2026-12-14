import CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace AuditCannasCh24ActualSO3NativeShiftGaugeCoordinatesAndSection

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection

theorem literal_actual_shifted_cotangent_radial_and_transverse_components
    (x : Position) (hx : x ≠ 0) (z : ActualShiftedZero x) :
    let q := z.val.1.proj
    let y := rieszVector z.val.1.snd
    let r := ‖q‖
    let u := r⁻¹ • q
    let v := bookCross (‖x‖⁻¹ • z.val.2.val) u
    let s := z.val.1.snd u
    q = r • u ∧ y = s • u + (‖x‖ / r) • v :=
  ⟨actualShiftGauge_position_radial hx z,actualShiftGauge_covector_reconstruct hx z⟩

theorem literal_actual_radial_pair_invariant
    (x : Position) (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    let k (w : ActualShiftedZero x) : ℝ × ℝ :=
      (‖w.val.1.proj‖, w.val.1.snd (‖w.val.1.proj‖⁻¹ • w.val.1.proj))
    k (g • z) = k z :=
  Prod.ext (actualShiftGaugeRadius_invariant g z) (actualShiftGaugeRadialCovector_invariant g z)

theorem literal_every_radial_pair_has_original_zero_representative_at_fixed_frame
    (x : Position) (hx : x ≠ 0) (r : GaugeRadialBase) (s : ℝ) :
    ∃ z : ActualShiftedZero x, ‖z.val.1.proj‖ = (r : ℝ) ∧
      z.val.1.snd (‖z.val.1.proj‖⁻¹ • z.val.1.proj) = s ∧ z.val.2.val = x ∧
      actualShiftGaugeFrame hx z = actualShiftGaugeFixedFrame hx :=
  ⟨actualShiftGaugeSection hx r s,actualShiftGaugeSection_radius hx r s,
    actualShiftGaugeSection_radialCovector hx r s,rfl,actualShiftGaugeSection_fixedFrame hx r s⟩

#print axioms literal_actual_shifted_cotangent_radial_and_transverse_components
#print axioms literal_actual_radial_pair_invariant
#print axioms literal_every_radial_pair_has_original_zero_representative_at_fixed_frame

end AuditCannasCh24ActualSO3NativeShiftGaugeCoordinatesAndSection
