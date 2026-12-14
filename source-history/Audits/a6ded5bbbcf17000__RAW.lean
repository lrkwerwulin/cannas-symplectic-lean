import CannasHarness.Chapter25ActualTorusWindingGauge

/-! Literal nonzero winding (1,-2): no global exp-angle on the real radian torus,
first and second periods really are 2π and −4π, and the inverse gauge produces
the exact covector dτ−dx+2dy on the true covering coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Chapter25ActualTorusWindingGauge.Raw
open Chapter24WeightedSupportCircle

theorem raw_actual_no_global_angle :
    ¬ (∃ θ : Radian × Radian → ℝ, Continuous θ ∧ ∀ z,
      Complex.exp ((θ z : ℂ)*Complex.I) = circlePhase (z.1 + (-2 : ℤ) • z.2)) := by
  intro h
  have he : ∃ θ : Base (2*Real.pi) → ℝ, Continuous θ ∧ ∀ z,
      Complex.exp ((θ z : ℂ)*Complex.I) = circlePhase (windingGauge (2*Real.pi) 1 (-2) z) := by
    obtain ⟨θ,hθ,ht⟩ := h
    exact ⟨θ,hθ,fun z ↦ by simpa [windingGauge] using ht z⟩
  have hz := (actual_radian_gauge_exp_real_angle_iff 1 (-2)).mp he
  exact (by decide : (1 : ℤ) ≠ 0) hz.1

theorem raw_every_cover_lift_periods (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (h : ∀ r s : ℝ, (F (r,s) : Radian) = (r : Radian) + (-2 : ℤ) • (s : Radian))
    (r s : ℝ) :
    F (r+2*Real.pi,s)-F (r,s) = 2*Real.pi ∧
      F (r,s+2*Real.pi)-F (r,s) = -4*Real.pi := by
  have hh (x : CoverBase) :
      (F x : Radian) = windingGauge (2*Real.pi) 1 (-2) (baseClass (2*Real.pi) x) := by
    simpa [windingGauge,baseClass] using h x.1 x.2
  obtain ⟨h1,h2⟩ := allCoverAngles_deck_shifts (2*Real.pi) Real.two_pi_pos 1 (-2) F hF hh (r,s)
  constructor
  · simpa using h1
  · convert h2 using 1
    norm_num
    ring

theorem raw_inverse_quotient_shear (τ x y : ℝ) :
    (windingGaugeHomeomorph (2*Real.pi) 1 (-2)).symm
        ((τ : Radian),((x : Radian),(y : Radian))) =
      (((τ-x+2*y : ℝ) : Radian),((x : Radian),(y : Radian))) := by
  change (windingGaugeHomeomorph (2*Real.pi) 1 (-2)).symm (totalClass (2*Real.pi) (τ,x,y)) = _
  rw [windingGauge_inverse_on_actual_coordinates]
  apply Prod.ext
  · change (((τ-affineAngle 1 (-2) (x,y) : ℝ) : Radian)) = _
    congr 1
    simp [affineAngle]
    ring
  · rfl

theorem raw_inverse_fiber_derivative (z : CoverTotal) (dτ dx dy : ℝ) :
    (fiberCovector.comp (fderiv ℝ (inverseLift 1 (-2)) z)) (dτ,dx,dy) = dτ-dx+2*dy := by
  rw [actual_inverseGauge_fiber_pullback]
  change dτ-(((1 : ℤ) : ℝ)*dx+(((-2 : ℤ) : ℝ))*dy) = _
  norm_num
  ring

#print axioms raw_actual_no_global_angle
#print axioms raw_every_cover_lift_periods
#print axioms raw_inverse_quotient_shear
#print axioms raw_inverse_fiber_derivative
end CannasHarness.Chapter25ActualTorusWindingGauge.Raw
