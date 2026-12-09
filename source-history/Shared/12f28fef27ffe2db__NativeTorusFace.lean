import CannasHarness.NativeTorusOrbitOrthant

noncomputable section
open scoped NNReal

namespace CannasHarness.NativeDelzant

theorem standardMomentOrthant_eq_zero_iff {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    standardMomentOrthant z i = 0 ↔ z i = 0 := by
  change (⟨Real.pi * Complex.normSq (z i), _⟩ : ℝ≥0) = 0 ↔ z i = 0
  constructor
  · intro h
    have h' : Real.pi * Complex.normSq (z i) = 0 := congrArg NNReal.toReal h
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h').resolve_left Real.pi_ne_zero)
  · intro h
    apply Subtype.ext
    change Real.pi * Complex.normSq (z i) = (0 : ℝ)
    simp [h]

theorem coordinateRotation_eq_iff_visiblePhase {n : ℕ}
    (q : NativeTorus n) (z : Fin n → ℂ) :
    coordinateRotation q z = z ↔ ∀ i, z i ≠ 0 → q i = 0 := by
  constructor
  · intro h i hz
    have h' : (AddCircle.toCircle (q i) : ℂ) * z i = 1 * z i := by
      simpa only [one_mul, coordinateRotation] using congrFun h i
    apply unitAddCirclePhase.injective
    apply Subtype.ext
    simpa only [unitAddCirclePhase, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero, Circle.coe_one] using
      mul_right_cancel₀ hz h'
  · intro h
    funext i
    change (AddCircle.toCircle (q i) : ℂ) * z i = z i
    by_cases hz : z i = 0
    · simp [hz]
    · simp [h i hz]

/-- The stabilizer in the original chart is the coordinate torus
on the zero facets of its moment value, including their intersections. -/
theorem coordinateRotation_eq_iff_positiveMoment {n : ℕ}
    (q : NativeTorus n) (z : Fin n → ℂ) :
    coordinateRotation q z = z ↔ ∀ i, 0 < standardMomentOrthant z i → q i = 0 := by
  rw [coordinateRotation_eq_iff_visiblePhase]
  exact forall_congr' (fun i => by
    rw [pos_iff_ne_zero]
    change (¬z i = 0 → q i = 0) ↔ (¬standardMomentOrthant z i = 0 → q i = 0)
    rw [standardMomentOrthant_eq_zero_iff])

theorem coordinateRotation_free_iff {n : ℕ} (z : Fin n → ℂ) :
    (∀ q : NativeTorus n, coordinateRotation q z = z → q = 0) ↔
      ∀ i, 0 < standardMomentOrthant z i := by
  classical
  constructor
  · intro h i
    by_contra hi
    have hz : z i = 0 := (standardMomentOrthant_eq_zero_iff z i).mp
      (le_antisymm (not_lt.mp hi) zero_le)
    let p : AddCircle (1 : ℝ) := unitAddCirclePhase.symm (-1 : Circle)
    have hp : p ≠ 0 := by
      intro he
      have hc := unitAddCirclePhase.apply_symm_apply (-1 : Circle)
      change unitAddCirclePhase p = -1 at hc
      rw [he] at hc
      have hc' := congrArg (fun x : Circle => (x : ℂ)) hc
      have hn : (1 : ℂ) = -1 := by
        simpa [unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using hc'
      norm_num at hn
    let q : NativeTorus n := fun j => if j = i then p else 0
    have hq : coordinateRotation q z = z := (coordinateRotation_eq_iff_visiblePhase q z).mpr
      (fun j hj => by
        have hj' : j ≠ i := fun e => hj (e.symm ▸ hz)
        simp [q, hj'])
    exact hp (by simpa [q] using congrFun (h q hq) i)
  · intro hb q hq
    funext i
    exact (coordinateRotation_eq_iff_positiveMoment q z).mp hq i (hb i)

end CannasHarness.NativeDelzant
