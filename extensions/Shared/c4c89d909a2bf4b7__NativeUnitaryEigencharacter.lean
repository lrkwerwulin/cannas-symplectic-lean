import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open scoped InnerProductSpace

namespace CannasHarness.NativeDelzant

section Abstract
variable {G V : Type*} [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [TopologicalSpace G] in
theorem unitary_norm_apply (ρ : G →* (V →ₗ[ℂ] V))
    (u : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (t : G) (x : V) : ‖ρ t x‖ = ‖x‖ := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (u t x x)
  simp only [inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (ρ t x), norm_nonneg x]

/-- The actual scalar label on a nonzero simultaneous eigenvector is a
continuous multiplicative, unit-modulus function; continuity uses only
the orbit of this vector. -/
theorem unitary_jointEigenvalue_character (ρ : G →* (V →ₗ[ℂ] V))
    (u : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y)
    (x : V) (hx : x ≠ 0) (hc : Continuous fun t : G => ρ t x)
    (χ : G → ℂ) (he : ∀ t, ρ t x = χ t • x) :
    χ 1 = 1 ∧ (∀ s t, χ (s * t) = χ s * χ t) ∧ (∀ t, ‖χ t‖ = 1) ∧ Continuous χ := by
  have hi := smul_left_injective (R := ℂ) hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hi
    change χ 1 • x = (1 : ℂ) • x
    rw [← he 1, map_one, one_smul]
    rfl
  · intro s t
    apply hi
    change χ (s * t) • x = (χ s * χ t) • x
    calc
      _ = ρ (s * t) x := (he (s*t)).symm
      _ = ρ s (ρ t x) := by rw [map_mul]; rfl
      _ = _ := by rw [he t, map_smul, he s, smul_smul, mul_comm]
  · intro t
    have h := unitary_norm_apply ρ u t x
    rw [he, norm_smul] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (h.trans (one_mul _).symm)
  · have h0 : inner ℂ x x ≠ 0 := inner_self_ne_zero.mpr hx
    have hread (t : G) : χ t = inner ℂ x (ρ t x) / inner ℂ x x := by
      rw [he, inner_smul_right, mul_div_cancel_right₀ _ h0]
    rw [show χ = fun t => inner ℂ x (ρ t x) / inner ℂ x x from funext hread]
    exact (continuous_inner.comp (continuous_const.prodMk hc)).div_const _

end Abstract
end CannasHarness.NativeDelzant
