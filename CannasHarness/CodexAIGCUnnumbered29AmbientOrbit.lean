import CannasHarness.CodexAIGCUnnumbered29FacePreimage

/-! Chapter 29, Theorem 29.4: the ambient torus orbit calculation.
This does not construct the reduced symplectic quotient. -/

set_option autoImplicit false
noncomputable section
open Set
namespace CannasHarness.Delzant
variable {d n : ℕ}

/-- The fibers of the displayed ambient moment map are precisely the
orbits of the literal diagonal action of the ambient coordinate torus. -/
theorem ch29AmbientMoment_eq_iff_diagonalOrbit (bounds : Fin d → ℝ)
    (z w : Fin d → ℂ) :
    ambientMoment bounds z = ambientMoment bounds w ↔
      ∃ a : Fin d → Circle, diagonalAction a z = w := by
  constructor
  · intro h
    have hn (i : Fin d) : ‖z i‖ = ‖w i‖ := by
      have hi := congrFun h i
      change bounds i - Real.pi * ‖z i‖ ^ 2 = bounds i - Real.pi * ‖w i‖ ^ 2 at hi
      have hs : Real.pi * ‖z i‖ ^ 2 = Real.pi * ‖w i‖ ^ 2 := by linarith
      have hs' := mul_left_cancel₀ Real.pi_ne_zero hs
      nlinarith [norm_nonneg (z i), norm_nonneg (w i)]
    have hpoint (i : Fin d) : ∃ a : Circle, (a : ℂ) * z i = w i := by
      by_cases hz : z i = 0
      · have hw : w i = 0 := norm_eq_zero.mp ((hn i).symm.trans (by simp [hz]))
        exact ⟨1, by simp [hz,hw]⟩
      · have hr : ‖w i / z i‖ = 1 := by
          rw [norm_div, ← hn i, div_self (norm_ne_zero_iff.mpr hz)]
        refine ⟨⟨w i / z i, mem_sphere_zero_iff_norm.mpr hr⟩, ?_⟩
        change (w i / z i) * z i = w i
        exact div_mul_cancel₀ _ hz
    choose a ha using hpoint
    exact ⟨a, funext ha⟩
  · rintro ⟨a, rfl⟩
    exact (ch29AmbientMoment_diagonalAction bounds a z).symm

/-- The real nonnegative square-root lift realizes any point of the
specified polytope by a point on the actual zero level. -/
theorem ch29Exists_zeroLevel_with_moment (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (x : Fin n → ℝ) (hx : x ∈ halfspacePolytope v bounds) :
    ∃ z ∈ zeroLevel v bounds, ambientMoment bounds z = dualProjection v x := by
  let z (i : Fin d) : ℂ := Real.sqrt ((bounds i - dualProjection v x i) / Real.pi)
  have hz : ambientMoment bounds z = dualProjection v x := by
    funext i
    have hnum := sub_nonneg.mpr (hx i)
    have harg := div_nonneg hnum Real.pi_pos.le
    change bounds i - Real.pi * ‖((Real.sqrt
      ((bounds i - dualProjection v x i) / Real.pi) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt harg,
      mul_comm Real.pi, div_mul_cancel₀ _ Real.pi_ne_zero]
    ring
  exact ⟨z, ⟨x,hz.symm⟩, hz⟩

/-- Theorem 29.4's existing formulation, pulled back to the actual zero
level. This is the orbit-and-image assertion, not a construction of
the quotient symplectic form or its moment-map property. -/
theorem ch29ReducedFiberSingleOrbit (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    reducedFiberSingleOrbitStatement v bounds := by
  intro _ _ x hx
  obtain ⟨z, hz, he⟩ := ch29Exists_zeroLevel_with_moment v bounds x hx
  refine ⟨z,hz,he,fun w _ hw ↦ ?_⟩
  exact (ch29AmbientMoment_eq_iff_diagonalOrbit bounds z w).mp (he.trans hw.symm)

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29AmbientMoment_eq_iff_diagonalOrbit

#print axioms CannasHarness.Delzant.ch29Exists_zeroLevel_with_moment
#print axioms CannasHarness.Delzant.ch29ReducedFiberSingleOrbit
