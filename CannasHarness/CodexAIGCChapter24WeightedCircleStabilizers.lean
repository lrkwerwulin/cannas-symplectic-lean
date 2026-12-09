import Mathlib.Analysis.Complex.Circle

/-! Cannas da Silva (January 2006), §24.5, printed p.150,
PDF physical p.158:b005: exact stabilizers on the negative weighted level.
This does not assert the subsequent orbifold-chart or cone-angle claim. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch24WeightedCircle

/-- The literal ((k,1)) circle action on the two complex coordinates. -/
@[reducible] def action (k : ℕ) : MulAction Circle (ℂ × ℂ) where
  smul g z := ((g : ℂ)^k * z.1, (g : ℂ) * z.2)
  one_smul z := by
    change ((↑(1 : Circle) : ℂ)^k * z.1, (↑(1 : Circle) : ℂ) * z.2) = z
    simp
  mul_smul g h z := by
    change ((↑(g*h) : ℂ)^k * z.1, (↑(g*h) : ℂ) * z.2) =
      ((g : ℂ)^k * ((h : ℂ)^k * z.1), (g : ℂ) * ((h : ℂ) * z.2))
    simp only [Circle.coe_mul, mul_pow, mul_assoc]

/-- The exact negatively normalized moment function in the example. -/
def moment (k : ℕ) (z : ℂ × ℂ) : ℝ :=
  -( (k : ℝ) * Complex.normSq z.1 + Complex.normSq z.2) / 2

theorem moment_action (k : ℕ) (g : Circle) (z : ℂ × ℂ) :
    moment k ((action k).smul g z) = moment k z := by
  change moment k (((g : ℂ)^k * z.1), (g : ℂ) * z.2) = moment k z
  simp [moment, map_mul, map_pow, Circle.normSq_coe]

/-- Actual stabilizer membership on the example's actual negative level:
trivial off the axis and the exact k-th root subgroup on the axis. -/
theorem stabilizer_on_negative_level (k : ℕ) (_hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (z : ℂ × ℂ) (hz : moment k z = ξ) (g : Circle) :
    letI : MulAction Circle (ℂ × ℂ) := action k
    g ∈ MulAction.stabilizer Circle z ↔
      (if z.2 = 0 then g ^ k = 1 else g = 1) := by
  classical
  change ((g : ℂ)^k * z.1, (g : ℂ) * z.2) = z ↔
    (if z.2 = 0 then g ^ k = 1 else g = 1)
  by_cases h : z.2 = 0
  · rw [if_pos h]
    have h1 : z.1 ≠ 0 := by
      intro h0
      have hm : moment k z = 0 := by simp [moment, h0, h]
      exact (ne_of_lt hξ) (hz.symm.trans hm)
    constructor
    · intro hg
      apply Circle.coe_eq_one.mp
      rw [Circle.coe_pow]
      have he := congrArg Prod.fst hg
      change (g : ℂ)^k * z.1 = z.1 at he
      exact mul_right_cancel₀ h1 (he.trans (one_mul _).symm)
    · intro hg
      have he : (g : ℂ)^k = 1 := by
        rw [← Circle.coe_pow, hg, Circle.coe_one]
      apply Prod.ext
      · change (g : ℂ)^k * z.1 = z.1
        rw [he,one_mul]
      · change (g : ℂ) * z.2 = z.2
        rw [h,mul_zero]
  · rw [if_neg h]
    constructor
    · intro hg
      apply Circle.coe_eq_one.mp
      have he := congrArg Prod.snd hg
      change (g : ℂ) * z.2 = z.2 at he
      exact mul_right_cancel₀ h (he.trans (one_mul _).symm)
    · rintro rfl
      simp

#print axioms moment_action
#print axioms stabilizer_on_negative_level
end CannasHarness.Smooth.Ch24WeightedCircle
