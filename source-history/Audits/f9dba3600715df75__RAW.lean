import CannasHarness.Chapter19ActualParticleStationarity

/-! Independently typed original `(ℝ³)^n`, weight, action and Newton formulas.
No stand-in for the interval integral, actual family, or the particle derivative. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval InnerProductSpace

namespace CannasHarness.Ch19ActualFamily.Raw

abbrev XYZ := EuclideanSpace ℝ (Fin 3)
abbrev Physical (n : ℕ) := Fin n → XYZ

theorem raw01_arbitrary_nonaffine_firstVariation {n : ℕ} (m : Fin n → ℝ)
    (V : Physical n → ℝ) (G : ℝ × ℝ → Physical n) (r a b : ℝ) (hr : 0 < r) (hab : a < b)
    (hV : ContDiff ℝ ∞ V) (hG : ContDiffOn ℝ ∞ G (Icc (-r) r ×ˢ Icc a b)) :
    let q := fun t => G (0,t)
    let c := fun t => fderivWithin ℝ G (Icc (-r) r ×ˢ Icc a b) (0,t) (1,0)
    HasDerivAt (fun e => ∫ t in a..b,
      (∑ i, m i/2 * ‖derivWithin (fun s => G (e,s)) (Icc a b) t i‖^2) - V (G (e,t)))
      (∫ t in a..b, (∑ i, m i * ⟪derivWithin q (Icc a b) t i,
        derivWithin c (Icc a b) t i⟫_ℝ) - fderiv ℝ V (q t) (c t)) 0 := by
  intro q c
  change HasDerivAt (fun e => actualParticleAction m V (fun t => G (e,t)) a b) _ 0
  have heq : (∫ t in a..b, fderiv ℝ (particleMechanicalLagrangian m V)
      (q t, derivWithin q (Icc a b) t) (c t, derivWithin c (Icc a b) t)) =
      ∫ t in a..b, (∑ i, m i * ⟪derivWithin q (Icc a b) t i,
        derivWithin c (Icc a b) t i⟫_ℝ) - fderiv ℝ V (q t) (c t) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [particleMechanicalLagrangian_fderiv m hV, massMomentum_apply]
  rw [← heq]
  exact actual_nonaffine_family_firstVariation (particleMechanicalLagrangian m V) G r a b
    hr hab (particleMechanicalLagrangian_smooth m hV) hG

theorem raw02_original_Newton_iff_actual_fixed_endpoint_stationary {n : ℕ} (m : Fin n → ℝ)
    (V : Physical n → ℝ) (q : ℝ → Physical n) (a b : ℝ) (hab : a < b)
    (hV : ContDiff ℝ ∞ V) (hq : ContDiffOn ℝ ∞ q (Icc a b)) :
    (∀ r : ℝ, ∀ G : ℝ × ℝ → Physical n, 0 < r →
      ContDiffOn ℝ ∞ G (Icc (-r) r ×ˢ Icc a b) →
      (∀ t ∈ Icc a b, G (0,t) = q t) →
      (∀ e ∈ Icc (-r) r, G (e,a) = G (0,a) ∧ G (e,b) = G (0,b)) →
      HasDerivAt (fun e => ∫ t in a..b,
        (∑ i, m i/2 * ‖derivWithin (fun s => G (e,s)) (Icc a b) t i‖^2) - V (G (e,t))) 0 0) ↔
    (∀ t ∈ Icc a b, ∀ i : Fin n, ∀ u : XYZ,
      m i * ⟪derivWithin (derivWithin (fun s => q s i) (Icc a b)) (Icc a b) t, u⟫_ℝ =
        -fderiv ℝ (fun y => V (Function.update (q t) i y)) (q t i) u) :=
  actualParticleStationary_iff_Newton m hab hV hq

#print axioms raw01_arbitrary_nonaffine_firstVariation
#print axioms raw02_original_Newton_iff_actual_fixed_endpoint_stationary

end CannasHarness.Ch19ActualFamily.Raw
