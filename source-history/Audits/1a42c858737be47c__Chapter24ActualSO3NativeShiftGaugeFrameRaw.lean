import CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrame

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator

namespace AuditCannasCh24ActualSO3NativeShiftGaugeFrame

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3NativeShiftFree
  Chapter24ActualSO3NativeShiftGaugeFrame

theorem literal_noncrosszero_shifted_level_positive_rotation_frame
    (x : Position) (hx : x ≠ 0) (z : ActualShiftedZero x) :
    let q := z.val.1.proj
    let y := rieszVector z.val.1.snd
    let a := z.val.2.val
    let u := ‖q‖⁻¹ • q
    let n := ‖x‖⁻¹ • a
    let v := bookCross n u
    0 < ‖q‖ ∧ bookCross q y = a ∧ ‖a‖ = ‖x‖ ∧ bookCross u v = n ∧
      ∃ g : G, g.val.det = 1 ∧ ∀ i : Fin 3,
        g.val i 0 = u i ∧ g.val i 1 = v i ∧ g.val i 2 = n i := by
  refine ⟨actualShiftGaugeRadius_pos hx z,actualShiftedZero_axial_constraint z,
    actualShiftGauge_axial_norm z,actualShiftGauge_cross_U_V hx z,actualShiftGaugeFrame hx z,
    (Matrix.mem_specialOrthogonalGroup_iff.mp (actualShiftGaugeFrame hx z).property).2,?_⟩
  intro i
  exact ⟨actualShiftGaugeFrame_columns hx z i 0,actualShiftGaugeFrame_columns hx z i 1,
    actualShiftGaugeFrame_columns hx z i 2⟩

#print axioms literal_noncrosszero_shifted_level_positive_rotation_frame

end AuditCannasCh24ActualSO3NativeShiftGaugeFrame
