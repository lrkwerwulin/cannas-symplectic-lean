import CannasHarness.Chapter24ActualTeardropFlatCone

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter24ActualTeardropFlatCone.Raw
open Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient

/-- The literal original negative moment level and its actual positive-pivot chart. -/
theorem originalFlatConeLaw (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (x y : PivotSlice (wts k) 0 ξ) (r s a b : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : coord k ξ x = (r : ℂ)*Complex.exp ((a : ℂ)*Complex.I))
    (hy : coord k ξ y = (s : ℂ)*Complex.exp ((b : ℂ)*Complex.I)) :
    actualFlatDistance k ξ hp (slicePointInPatch (wts k) 0 ξ x)
      (slicePointInPatch (wts k) 0 ξ y) =
        Real.sqrt (r^2+s^2-2*r*s*Real.cos ‖((a-b : ℝ) :
          AddCircle (2*Real.pi/(k : ℝ)))‖) :=
  actualFlatDistance_cone k ξ hk hp x y r s a b hr hs hx hy

theorem literalEntireRadius (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (z : ℂ) :
    (∃ x : PivotSlice (wts k) 0 ξ, x.val.val 1 = z) ↔ ‖z‖^2 < -2*ξ :=
  exists_slice_coord k ξ hk z

theorem literalAngularLinkDiameter (k : ℕ) (hk : 2 ≤ k) :
    (∀ a : AddCircle (2*Real.pi/(k : ℝ)), ‖a‖ ≤ Real.pi/(k : ℝ)) ∧
    ‖((Real.pi/(k : ℝ) : ℝ) : AddCircle (2*Real.pi/(k : ℝ)))‖ = Real.pi/(k : ℝ) := by
  have h := angular_diameter k hk
  have he : period k / 2 = Real.pi/(k : ℝ) := by unfold period; ring
  rw [he] at h
  exact ⟨h.1,h.2.1⟩

#print axioms originalFlatConeLaw
#print axioms literalEntireRadius
#print axioms literalAngularLinkDiameter
end CannasHarness.Chapter24ActualTeardropFlatCone.Raw
