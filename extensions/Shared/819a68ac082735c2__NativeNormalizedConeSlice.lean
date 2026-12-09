import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

set_option autoImplicit false

noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The height-one section of a finite positive cone is exactly the convex hull
of the normalized generators. The indexing need not be injective. -/
theorem nativeConeSlice_eq_convexHull_normalized {ι : Type*} [Fintype ι]
    (v : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : ∀ i, 0 < f (v i)) :
    {x | (∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = x) ∧ f x = 1} =
      convexHull ℝ (range (fun i ↦ (f (v i))⁻¹ • v i)) := by
  classical
  let z (i : ι) : E := (f (v i))⁻¹ • v i
  have hz (i : ι) : f (z i) = 1 := by
    simp only [z, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hf i).ne'
  change _ = convexHull ℝ (range z)
  ext x
  constructor
  · rintro ⟨⟨a, ha, hax⟩, hfx⟩
    let b (i : ι) : ℝ := a i * f (v i)
    have hb1 : ∑ i, b i = 1 := by
      rw [← hax, map_sum] at hfx
      simpa only [b, map_smul, smul_eq_mul] using hfx
    refine mem_convexHull_of_exists_fintype b z
      (fun i ↦ mul_nonneg (ha i) (hf i).le) hb1 (fun i ↦ ⟨i, rfl⟩) ?_
    rw [← hax]
    apply Finset.sum_congr rfl
    intro i _
    simp only [z, b, smul_smul, mul_assoc, mul_inv_cancel₀ (hf i).ne', mul_one]
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, b, hb, hb1, hbx⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hb1] at hbx
    have hfx : f x = 1 := by
      rw [← hbx, map_sum]
      simpa only [map_smul, smul_eq_mul, hz, mul_one] using hb1
    refine ⟨⟨fun i ↦ if i ∈ s then b i * (f (v i))⁻¹ else 0, ?_, ?_⟩, hfx⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact mul_nonneg (hb i hi) (inv_nonneg.mpr (hf i).le)
      · exact le_rfl
    · rw [← hbx]
      rw [← Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) s.subset_univ]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [hi, if_true, z, mul_smul]
      · intro i _ hi
        simp [hi]

end CannasHarness.Delzant
