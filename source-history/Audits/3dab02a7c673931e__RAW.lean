import CannasHarness.Chapter25ActualPuncturedDeterminantalCone

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open CannasHarness.Smooth.Ch25Conifold

namespace CannasChapter25ConifoldRaw

theorem literal_determinantal_link_has_sphere_retract_and_radial_product :
    let δ : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun A =>
      A.1.1 * A.2.2 - A.1.2 * A.2.1
    let L : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {A | δ A = 0 ∧
      Complex.normSq A.1.1 + Complex.normSq A.1.2 +
        (Complex.normSq A.2.1 + Complex.normSq A.2.2) = 1}
    let S : Set (ℝ × ℝ × ℝ) := {x | x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1}
    IsCompact L ∧
      (∃ (i : S → L) (r : L → S), Continuous i ∧ Continuous r ∧ r ∘ i = id) ∧
      Nonempty (({t : ℝ // 0 < t} × L) ≃ₜ {A : (ℂ × ℂ) × (ℂ × ℂ) // δ A = 0 ∧ A ≠ 0}) :=
  ⟨matrixLink_compact,actualDeterminantalLink_sphere_retract,
    ⟨puncturedDeterminantalConeHomeomorph⟩⟩

#print axioms literal_determinantal_link_has_sphere_retract_and_radial_product
end CannasChapter25ConifoldRaw
