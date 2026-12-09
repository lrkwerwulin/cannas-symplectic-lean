import CannasHarness.CodexAIGCUnnumbered29Compactness

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set
variable {d n : ℕ}

/-- The affine-plane parametrization of §29.4. -/
def ch29ShiftedDualProjection (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) : Fin d → ℝ :=
  dualProjection v x - bounds

/-- The closed negative orthant in the actual facet coordinate space. -/
def ch29NegativeOrthant (d : ℕ) : Set (Fin d → ℝ) := {a | ∀ i, a i ≤ 0}

theorem ch29ShiftedDualProjection_mem_orthant_iff
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (x : Fin n → ℝ) :
    ch29ShiftedDualProjection v bounds x ∈ ch29NegativeOrthant d ↔
      x ∈ halfspacePolytope v bounds := by
  change (∀ i, dualProjection v x i - bounds i ≤ 0) ↔ (∀ i, dualProjection v x i ≤ bounds i)
  simp only [sub_nonpos]

/-- The displayed claim in §29.4: the shifted actual polytope is exactly
the intersection of the negative orthant with the shifted dual image. -/
theorem ch29Shifted_image_eq_orthant_inter_plane (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) :
    ch29ShiftedDualProjection v bounds '' halfspacePolytope v bounds =
      ch29NegativeOrthant d ∩ range (ch29ShiftedDualProjection v bounds) := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(ch29ShiftedDualProjection_mem_orthant_iff v bounds x).mpr hx, ⟨x,rfl⟩⟩
  · rintro ⟨ha,⟨x,rfl⟩⟩
    exact ⟨x,(ch29ShiftedDualProjection_mem_orthant_iff v bounds x).mp ha,rfl⟩

/-- The normalization in §29.4 is the same zero level as in §29.2. -/
theorem ch29UnshiftedMoment_preimage_plane_eq_zeroLevel
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    ambientMoment (0 : Fin d → ℝ) ⁻¹' range (ch29ShiftedDualProjection v bounds) =
      zeroLevel v bounds := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    funext i
    have he := congrFun hx i
    change dualProjection v x i - bounds i = 0 - Real.pi * ‖z i‖ ^ 2 at he
    change dualProjection v x i = bounds i - Real.pi * ‖z i‖ ^ 2
    linarith
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    funext i
    have he := congrFun hx i
    change dualProjection v x i = bounds i - Real.pi * ‖z i‖ ^ 2 at he
    change dualProjection v x i - bounds i = 0 - Real.pi * ‖z i‖ ^ 2
    linarith

/-- The actual unshifted moment-map image of the affine-level set. -/
theorem ch29UnshiftedMoment_image_affine_level
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    ambientMoment (0 : Fin d → ℝ) ''
        (ambientMoment (0 : Fin d → ℝ) ⁻¹' range (ch29ShiftedDualProjection v bounds)) =
      ch29NegativeOrthant d ∩ range (ch29ShiftedDualProjection v bounds) := by
  rw [ch29UnshiftedMoment_preimage_plane_eq_zeroLevel, ← ch29Shifted_image_eq_orthant_inter_plane]
  ext a
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hm : ambientMoment bounds z ∈ ambientMoment bounds '' zeroLevel v bounds := ⟨z,hz,rfl⟩
    rw [ch29AmbientMoment_image_zeroLevel] at hm
    obtain ⟨x,hx,he⟩ := hm
    refine ⟨x,hx,?_⟩
    funext i
    have hh := congrFun he i
    change dualProjection v x i = bounds i - Real.pi * ‖z i‖ ^ 2 at hh
    change dualProjection v x i - bounds i = 0 - Real.pi * ‖z i‖ ^ 2
    linarith
  · rintro ⟨x,hx,rfl⟩
    have hm : dualProjection v x ∈ ambientMoment bounds '' zeroLevel v bounds := by
      rw [ch29AmbientMoment_image_zeroLevel]
      exact ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hm
    refine ⟨z,hz,?_⟩
    funext i
    have hh := congrFun he i
    change bounds i - Real.pi * ‖z i‖ ^ 2 = dualProjection v x i at hh
    change 0 - Real.pi * ‖z i‖ ^ 2 = dualProjection v x i - bounds i
    linarith

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29Shifted_image_eq_orthant_inter_plane
#print axioms CannasHarness.Delzant.ch29UnshiftedMoment_preimage_plane_eq_zeroLevel
#print axioms CannasHarness.Delzant.ch29UnshiftedMoment_image_affine_level
