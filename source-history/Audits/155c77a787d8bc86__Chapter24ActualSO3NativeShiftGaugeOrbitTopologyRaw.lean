import CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace AuditCannasCh24ActualSO3NativeShiftGaugeOrbitTopology

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame Chapter24ActualSO3NativeShiftGaugeCoordinates
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeOrbitFibers
  Chapter24ActualSO3NativeShiftGaugeOrbitTopology

theorem literal_original_radial_pair_fibers_are_orbits
    (x : Position) (hx : x ≠ 0) (z w : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    let f (k : ActualShiftedZero x) : ℝ × ℝ :=
      (‖k.val.1.proj‖, k.val.1.snd (‖k.val.1.proj‖⁻¹ • k.val.1.proj))
    (∃ g : G, g • z = w) ↔ f z = f w := by
  letI := actualShiftedZeroMulAction x
  let f (k : ActualShiftedZero x) : ℝ × ℝ :=
    (‖k.val.1.proj‖, k.val.1.snd (‖k.val.1.proj‖⁻¹ • k.val.1.proj))
  change (∃ g : G, g • z = w) ↔ f z = f w
  rw [actualShiftGauge_sameOrbit_iff hx z w]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem literal_original_radial_orbit_quotient_homeomorph_with_fixed_section
    (x : Position) (hx : x ≠ 0) :
    letI := actualShiftedZeroMulAction x
    ∃ H : Quotient (MulAction.orbitRel G (ActualShiftedZero x)) ≃ₜ ({r : ℝ // 0 < r} × ℝ),
      (∀ z : ActualShiftedZero x,
        (H (Quotient.mk'' z)).1.val = ‖z.val.1.proj‖ ∧
        (H (Quotient.mk'' z)).2 = z.val.1.snd (‖z.val.1.proj‖⁻¹ • z.val.1.proj)) ∧
      (∀ r : {r : ℝ // 0 < r} × ℝ,
        H.symm r = Quotient.mk'' (actualShiftGaugeSection hx r.1 r.2)) := by
  letI := actualShiftedZeroMulAction x
  refine ⟨actualShiftGaugeOrbitHomeomorph hx,?_,actualShiftGaugeOrbitHomeomorph_symm_apply hx⟩
  intro z
  change (actualShiftGaugeOrbitHomeomorph hx (Quotient.mk'' z)).1.val = ‖z.val.1.proj‖ ∧
    (actualShiftGaugeOrbitHomeomorph hx (Quotient.mk'' z)).2 =
      z.val.1.snd (‖z.val.1.proj‖⁻¹ • z.val.1.proj)
  rw [actualShiftGaugeOrbitHomeomorph_mk]
  exact ⟨rfl,rfl⟩

#print axioms literal_original_radial_pair_fibers_are_orbits
#print axioms literal_original_radial_orbit_quotient_homeomorph_with_fixed_section

end AuditCannasCh24ActualSO3NativeShiftGaugeOrbitTopology
