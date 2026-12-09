import CannasHarness.CodexAIGCUnnumbered15ProjectiveCharts

/-! §27.3, physical p.180 b003: the literal scalar component and its
image on the genuine complex projective line. The Hamiltonian
differential identity is not claimed here. -/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth.Ch27CP1Moment

open Ch15ProjectiveCharts

private def denom (v : Homogeneous 1) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2

private theorem denom_pos (v : Homogeneous 1) (hv : v ≠ 0) : 0 < denom v := by
  by_contra! h
  have h0 : ‖v 0‖ = 0 := by
    unfold denom at h
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have h1 : ‖v 1‖ = 0 := by
    unfold denom at h
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  apply hv
  funext i
  fin_cases i
  · exact norm_eq_zero.mp h0
  · exact norm_eq_zero.mp h1

private def raw (v : Homogeneous 1) : ℝ := -(1/2) * (‖v 1‖ ^ 2 / denom v)

/-- The exact normalized scalar formula of the source block, descending
through the actual homogeneous quotient. -/
def scalarMomentComponent : CP 1 → ℝ :=
  Projectivization.lift (fun v => raw v.1) (by
    intro a b c h
    have hc : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at h
      exact a.2 h
    unfold raw denom
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))])

theorem scalarMomentComponent_mk (v : Homogeneous 1) (hv : v ≠ 0) :
    scalarMomentComponent (Projectivization.mk ℂ v hv) =
      -(1/2) * (‖v 1‖ ^ 2 / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := rfl

/-- The entire moment interval of the displayed scalar function, not just
bounds or the images of its endpoints. -/
theorem scalarMomentComponent_range :
    Set.range scalarMomentComponent = Set.Icc (-(1/2 : ℝ)) 0 := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    rw [← Projectivization.mk_rep z, scalarMomentComponent_mk]
    have hp := denom_pos z.rep z.rep_nonzero
    have hlo : 0 ≤ (‖z.rep 1‖ ^ 2 / denom z.rep) :=
      div_nonneg (sq_nonneg _) hp.le
    have hhi : ‖z.rep 1‖ ^ 2 / denom z.rep ≤ 1 :=
      (div_le_one hp).mpr (by unfold denom; nlinarith [sq_nonneg ‖z.rep 0‖])
    change -(1/2 : ℝ) ≤ -(1/2) * (‖z.rep 1‖ ^ 2 / denom z.rep) ∧
      -(1/2) * (‖z.rep 1‖ ^ 2 / denom z.rep) ≤ 0
    exact ⟨by linarith, by linarith⟩
  · intro hx
    let r : ℝ := -2*x
    have h₀ : 0 ≤ r := by dsimp [r]; linarith [hx.2]
    have h₁ : 0 ≤ 1-r := by dsimp [r]; linarith [hx.1]
    let v : Homogeneous 1 := ![(Real.sqrt (1-r) : ℂ), (Real.sqrt r : ℂ)]
    have hv0 : ‖v 0‖ ^ 2 = 1-r := by
      change ‖((Real.sqrt (1-r) : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt h₁]
    have hv1 : ‖v 1‖ ^ 2 = r := by
      change ‖((Real.sqrt r : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt h₀]
    have hd : denom v = 1 := by unfold denom; rw [hv0,hv1]; ring
    have hv : v ≠ 0 := by
      intro hz
      rw [hz] at hd
      norm_num [denom] at hd
    refine ⟨Projectivization.mk ℂ v hv, ?_⟩
    change -(1/2 : ℝ) * (‖v 1‖ ^ 2 / denom v) = x
    rw [hv1,hd,div_one]
    simp [r]

end CannasHarness.Smooth.Ch27CP1Moment

#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent
#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_mk
#print axioms CannasHarness.Smooth.Ch27CP1Moment.scalarMomentComponent_range
