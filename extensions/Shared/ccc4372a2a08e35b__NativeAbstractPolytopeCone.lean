import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Module

set_option autoImplicit false

noncomputable section
open Set
open scoped BigOperators

namespace CannasHarness.Delzant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The radial tangent cone, defined without a half-space representation. -/
def nativePolytopeTangentDirections (K : Set E) (p : E) : Set E :=
  {w | ∃ t : ℝ, 0 < t ∧ p + t • w ∈ K}

/-- For a finite convex hull, actual directions entering the polytope after a
positive step are exactly the nonnegative combinations of generator differences. -/
theorem nativePolytopeTangentDirections_iff_nonneg_sum
    (s : Finset E) (p w : E) (hp : p ∈ convexHull ℝ (s : Set E)) :
    w ∈ nativePolytopeTangentDirections (convexHull ℝ (s : Set E)) p ↔
      ∃ a : E → ℝ, (∀ q ∈ s, 0 ≤ a q) ∧ ∑ q ∈ s, a q • (q - p) = w := by
  constructor
  · rintro ⟨t, ht, htK⟩
    obtain ⟨b, hb, hb1, hq⟩ := Finset.mem_convexHull'.1 htK
    refine ⟨fun q ↦ t⁻¹ * b q, fun q hq' ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hb q hq'), ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [hq, hb1, one_smul, smul_add, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  · rintro ⟨a, ha, hwa⟩
    let A : ℝ := ∑ q ∈ s, a q
    have hA : 0 ≤ A := Finset.sum_nonneg ha
    by_cases hz : A = 0
    · have hall : ∀ q ∈ s, a q = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hz
      have hw0 : w = 0 := by
        rw [← hwa]
        exact Finset.sum_eq_zero fun q hq ↦ by rw [hall q hq, zero_smul]
      exact ⟨1, one_pos, by simpa [hw0] using hp⟩
    · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
      refine ⟨A⁻¹, inv_pos.mpr hpos, Finset.mem_convexHull'.2
        ⟨fun q ↦ A⁻¹ * a q, fun q hq ↦ mul_nonneg (inv_nonneg.mpr hA) (ha q hq), ?_, ?_⟩⟩
      · rw [← Finset.mul_sum]
        exact inv_mul_cancel₀ hz
      · have hbase : ∑ q ∈ s, a q • q = w + A • p := by
          rw [← hwa]
          simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, A]
        simp only [mul_smul, ← Finset.smul_sum]
        rw [hbase, smul_add, smul_smul, inv_mul_cancel₀ hz, one_smul, add_comm]

/-- A supporting functional at p can be checked on the cone without invoking
separation of the ambient polytope by facets. -/
theorem nativePolytopeTangentDirections_supporting_iff
    (K : Set E) (p : E) (f : E →ₗ[ℝ] ℝ) :
    (∀ x ∈ K, f x ≤ f p) ↔
      ∀ w ∈ nativePolytopeTangentDirections K p, f w ≤ 0 := by
  constructor
  · intro hs w hw
    obtain ⟨t, ht, hx⟩ := hw
    have h := hs _ hx
    rw [map_add, map_smul, smul_eq_mul] at h
    exact nonpos_of_mul_nonpos_right (nonpos_of_add_le_right h) ht
  · intro hs x hx
    have hh : x - p ∈ nativePolytopeTangentDirections K p :=
      ⟨1, one_pos, by simpa [add_comm p] using hx⟩
    have h := hs _ hh
    rwa [map_sub, sub_nonpos] at h

end CannasHarness.Delzant
