import CannasHarness.CodexAIGCChapter24WeightedCirclePositiveSlice
import Mathlib.GroupTheory.GroupAction.Defs

/-! Cannas §24.5: explicit invariants on the literal negative weighted level,
separating the actual circle orbits. This is a set-theoretic assertion. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

/-- Restriction of the original action, not a transported action. -/
@[reducible] def negativeLevelCircleAction (k : ℕ) (ξ : ℝ) :
    MulAction Circle (NegativeLevel k ξ) where
  smul g z := ⟨(action k).smul g z.val, (moment_action k g z.val).trans z.property⟩
  one_smul z := Subtype.ext ((action k).one_smul z.val)
  mul_smul g h z := Subtype.ext ((action k).mul_smul g h z.val)

/-- Squared height of the second coordinate and the weighted complex phase polynomial. -/
def weightedOrbitInvariant (k : ℕ) (z : ℂ × ℂ) : ℝ × ℂ :=
  (Complex.normSq z.2, z.1 * (starRingEnd ℂ z.2) ^ k)

private theorem invariant_action (k : ℕ) (g : Circle) (z : ℂ × ℂ) :
    weightedOrbitInvariant k ((action k).smul g z) = weightedOrbitInvariant k z := by
  apply Prod.ext
  · change Complex.normSq ((g : ℂ) * z.2) = Complex.normSq z.2
    rw [map_mul, Circle.normSq_coe, one_mul]
  · change ((g : ℂ)^k * z.1) * (starRingEnd ℂ ((g : ℂ) * z.2))^k =
      z.1 * (starRingEnd ℂ z.2)^k
    rw [map_mul, mul_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    calc
      _ = ((g : ℂ)^k * ((g : ℂ)⁻¹)^k) * (z.1 * (starRingEnd ℂ z.2)^k) := by ring
      _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (Circle.coe_ne_zero g), one_pow, one_mul]

private def equalNormPhase (u v : ℂ) (hu : u ≠ 0)
    (hn : Complex.normSq v = Complex.normSq u) : Circle :=
  ⟨v / u, by
    change v / u ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div]
    have hnorm : ‖v‖ = ‖u‖ := by
      apply (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)).mp
      simpa only [Complex.normSq_eq_norm_sq] using hn
    rw [hnorm, div_self (norm_ne_zero_iff.mpr hu)]⟩

private theorem equalNormPhase_mul (u v : ℂ) (hu : u ≠ 0)
    (hn : Complex.normSq v = Complex.normSq u) :
    (equalNormPhase u v hu hn : ℂ) * u = v :=
  div_mul_cancel₀ _ hu

/-- The two invariants classify all orbits on the negative level, including
both axes. The relation is the actual Mathlib orbit relation of the restricted action. -/
theorem negativeLevel_orbitRel_iff_invariant (k : ℕ) (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (z w : NegativeLevel k ξ) :
    letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
    MulAction.orbitRel Circle (NegativeLevel k ξ) w z ↔
      weightedOrbitInvariant k w.val = weightedOrbitInvariant k z.val := by
  letI : MulAction Circle (NegativeLevel k ξ) := negativeLevelCircleAction k ξ
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact invariant_action k g z.val
  · intro h
    have h2 : Complex.normSq w.val.2 = Complex.normSq z.val.2 := congrArg Prod.fst h
    have hc : w.val.1 * (starRingEnd ℂ w.val.2)^k =
        z.val.1 * (starRingEnd ℂ z.val.2)^k := congrArg Prod.snd h
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    by_cases hz : z.val.2 = 0
    · have hw : w.val.2 = 0 := Complex.normSq_eq_zero.mp (by simpa [hz] using h2)
      have hlz := z.property
      have hlw := w.property
      change -((k : ℝ) * Complex.normSq z.val.1 + Complex.normSq z.val.2) / 2 = ξ at hlz
      change -((k : ℝ) * Complex.normSq w.val.1 + Complex.normSq w.val.2) / 2 = ξ at hlw
      simp only [hz, hw, map_zero, add_zero] at hlz hlw
      have h1 : Complex.normSq w.val.1 = Complex.normSq z.val.1 := by
        apply mul_left_cancel₀ hkR.ne'
        linarith
      have hnz : z.val.1 ≠ 0 := by
        intro he
        simp [he] at hlz
        linarith
      let a := equalNormPhase z.val.1 w.val.1 hnz h1
      obtain ⟨t,ht⟩ := Circle.exp_surjective a
      let g := Circle.exp (t / k)
      have hg : g ^ k = a := by
        unfold g
        rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hkR.ne', ht]
      refine ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (g : ℂ)^k * z.val.1 = w.val.1
        rw [← Circle.coe_pow, hg]
        exact equalNormPhase_mul _ _ _ _
      · change (g : ℂ) * z.val.2 = w.val.2
        rw [hz,hw,mul_zero]
    · let g := equalNormPhase z.val.2 w.val.2 hz h2
      have hg : (g : ℂ) * z.val.2 = w.val.2 := equalNormPhase_mul _ _ _ _
      refine ⟨g, Subtype.ext (Prod.ext ?_ hg)⟩
      change (g : ℂ)^k * z.val.1 = w.val.1
      have hsame := (invariant_action k g z.val).trans h.symm
      have he := congrArg Prod.snd hsame
      change ((g : ℂ)^k * z.val.1) * (starRingEnd ℂ ((g : ℂ) * z.val.2))^k =
        w.val.1 * (starRingEnd ℂ w.val.2)^k at he
      rw [hg] at he
      apply mul_right_cancel₀ _ he
      exact pow_ne_zero _ ((map_ne_zero _).2 (by rw [← hg]; exact mul_ne_zero (Circle.coe_ne_zero g) hz))

#print axioms negativeLevel_orbitRel_iff_invariant
end CannasHarness.Smooth.Ch24WeightedCircle
