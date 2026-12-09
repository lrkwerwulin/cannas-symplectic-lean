import CannasHarness.CodexAIGCUnnumbered29Stabilizers

/-! §29.2, printed p. 184: the inverse image of a face in the zero level. -/

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- The part of the polytope on the specified facet hyperplanes. -/
def ch29FacetIntersection (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (I : Finset (Fin d)) : Set (Fin n → ℝ) :=
  {x ∈ halfspacePolytope v bounds | ∀ i ∈ I, dualProjection v x i = bounds i}

/-- The inverse image of the specified face within the actual zero level
is exactly where all the indicated complex coordinates vanish. -/
theorem ch29FacetIntersection_preimage (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (I : Finset (Fin d)) :
    zeroLevel v bounds ∩ ambientMoment bounds ⁻¹' (dualProjection v '' ch29FacetIntersection v bounds I) =
      {z ∈ zeroLevel v bounds | ∀ i ∈ I, z i = 0} := by
  ext z
  constructor
  · rintro ⟨hz,x,hx,he⟩
    exact ⟨hz, fun i hi ↦ (ch29Active_iff_zero_of_moment v bounds x z he.symm i).mp (hx.2 i hi)⟩
  · rintro ⟨hz,hzI⟩
    have hzLevel := hz
    obtain ⟨x,hx⟩ := hz
    refine ⟨hzLevel, x, ⟨?_, fun i hi ↦ (ch29Active_iff_zero_of_moment v bounds x z hx.symm i).mpr
      (hzI i hi)⟩, hx⟩
    intro i
    change dualProjection v x i ≤ bounds i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)

/-- The literal coordinate torus action preserves the ambient moment. -/
theorem ch29AmbientMoment_diagonalAction (bounds : Fin d → ℝ)
    (a : Fin d → Circle) (z : Fin d → ℂ) :
    ambientMoment bounds (diagonalAction a z) = ambientMoment bounds z := by
  funext i
  have h : ‖(a i : ℂ) * z i‖ = ‖z i‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  simp only [ambientMoment, diagonalAction, h]

/-- Consequently the literal coordinate torus action preserves the actual
zero level. -/
theorem ch29DiagonalAction_preserves_zeroLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : Fin d → Circle) (z : Fin d → ℂ) :
    diagonalAction a z ∈ zeroLevel v bounds ↔ z ∈ zeroLevel v bounds := by
  change ambientMoment bounds (diagonalAction a z) ∈ range (dualProjection v) ↔
    ambientMoment bounds z ∈ range (dualProjection v)
  rw [ch29AmbientMoment_diagonalAction]

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29FacetIntersection_preimage
#print axioms CannasHarness.Delzant.ch29AmbientMoment_diagonalAction
#print axioms CannasHarness.Delzant.ch29DiagonalAction_preserves_zeroLevel
