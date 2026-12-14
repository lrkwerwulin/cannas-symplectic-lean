import CannasHarness.Chapter16ActualHW12AmbientFSForm

/-! Independent original exercise target: the real alternate form
identified with the actual mixed derivative is pulled back by the
actual affine map on the whole nonzero first-coordinate domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff ComplexConjugate Topology BigOperators
open CannasHarness.Ch16HW12Log CannasHarness.Ch16ActualPotential

variable {n : ℕ}
local notation "V" => Fin (n+1) → ℂ

theorem raw_HW12_3_actual_normalized_FS_form_pullback (z : V) (hz : z 0 ≠ 0) :
    let P : V → V := fun w j => if j=0 then (w 0)⁻¹ else w j / w 0
    let ρ : V → ℝ := fun w => Real.log ((∑ j, Complex.normSq (w j)) + 1)
    (P z 0 ≠ 0) ∧
    (ContDiff ℝ ∞ (hw12ActualAmbientFS (n:=n))) ∧
    (∀ x u v : V, (hw12ActualAmbientFS x ![u,v] : ℂ) =
      (Complex.I / 2) * potentialTruePartialDbarValue ρ x u v) ∧
    ((hw12ActualAmbientFS (P z)).compContinuousLinearMap (fderiv ℝ P z) =
      hw12ActualAmbientFS z) := by
  exact ⟨hw12OriginalTransition_maps_original_domain hz,hw12ActualAmbientFS_smooth,
    hw12ActualAmbientFS_original_normalization,
    hw12ActualAmbientFS_is_preserved_on_original_domain z hz⟩

#print axioms raw_HW12_3_actual_normalized_FS_form_pullback
