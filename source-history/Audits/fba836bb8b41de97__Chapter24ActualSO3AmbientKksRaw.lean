import CannasHarness.Chapter24ActualSO3AmbientKks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter24ActualSO3AmbientKksRaw
open Chapter22ActualSO3CotangentLift Chapter24ActualSO3AmbientKks

theorem actual_ambient_axial_kks_smooth_and_normalized_raw :
    ContDiffOn ℝ ∞ actualAmbientKksForm {x : Position | x ≠ 0} ∧
      ∀ (x : Position) (m : Fin 2 → Position),
        actualAmbientKksForm x m =
          inner ℝ x (bookCross (m 0) (m 1)) / inner ℝ x x :=
  ⟨actualAmbientKksForm_contDiffOn,actualAmbientKksForm_eval⟩

#print axioms actual_ambient_axial_kks_smooth_and_normalized_raw
end CannasHarness.Chapter24ActualSO3AmbientKksRaw
