import CannasHarness.CodexAIGCToric

/-! Cannas da Silva, January 2006, §29.4, printed p. 187.
The unnumbered affine slice claim is separate from Lemma 29.2. -/

set_option autoImplicit false

namespace CannasHarness.Delzant

variable {n d : ℕ}

/-- The affine map π* − λ used for the affine-slice presentation. -/
noncomputable def affineSliceMap (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) : Fin d → ℝ :=
  fun i ↦ dualProjection v x i - bounds i

/-- The image of the half-space polytope under π* − λ is precisely the
intersection of its affine image with the closed nonpositive orthant.
Neither simplicity nor unimodularity is needed for this equality. -/
theorem affineSliceImage (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    affineSliceMap v bounds '' halfspacePolytope v bounds =
      {y : Fin d → ℝ | ∀ i : Fin d, y i ≤ 0} ∩ Set.range (affineSliceMap v bounds) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (∀ i : Fin d, dualProjection v x i ≤ bounds i) at hx
    exact ⟨fun i ↦ sub_nonpos.mpr (hx i), ⟨x, rfl⟩⟩
  · rintro ⟨hy, x, rfl⟩
    change (∀ i : Fin d, dualProjection v x i - bounds i ≤ 0) at hy
    exact ⟨x, fun i ↦ sub_nonpos.mp (hy i), rfl⟩

#print axioms affineSliceImage

end CannasHarness.Delzant
