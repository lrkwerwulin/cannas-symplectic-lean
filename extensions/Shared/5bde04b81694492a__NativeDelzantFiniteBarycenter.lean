import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual positive finite barycenter admits a continuation of
every ray from an arbitrary point of the affine span back into the
finite hull. This is the elementary relative-interior step needed for
exhausting and deduplicating original Delzant facets. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The equal-weight barycenter of a nonempty finite convex hull lies on
an open segment from every affine-span point to another hull point. -/
theorem exists_barycenter_with_continuation {s : Set E} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ x ∈ convexHull ℝ s, ∀ y ∈ affineSpan ℝ s,
      ∃ z ∈ convexHull ℝ s, x ∈ openSegment ℝ y z := by
  classical
  let I := ↥s
  letI : Fintype I := hs.fintype
  letI : Nonempty I := hne.to_subtype
  let p : I → E := Subtype.val
  have hp : ∀ i, p i ∈ s := fun i ↦ i.property
  have hrange : range p = s := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact hp i
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  let c : ℝ := (Fintype.card I : ℝ)⁻¹
  have hCard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hc : 0 < c := inv_pos.mpr hCard
  have hcs : (∑ _i : I, c) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hCard.ne'
  let x := ∑ i : I, c • p i
  refine ⟨x,mem_convexHull_of_exists_fintype (fun _ : I ↦ c) p
    (fun _ ↦ hc.le) hcs hp rfl,?_⟩
  intro y hy
  rw [← hrange] at hy
  obtain ⟨w,hw1,hyw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hy
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hyw
  obtain ⟨M,hM⟩ := (Set.finite_range w).bddAbove
  let m := max 0 M
  let t := c / (1+m)
  have hm : 0 ≤ m := le_max_left _ _
  have ht0 : 0 < t := div_pos hc (add_pos_of_pos_of_nonneg zero_lt_one hm)
  have ht1 : t*(1+m) = c := div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one hm).ne'
  let v (i : I) := (1+t)*c - t*w i
  have hv0 (i : I) : 0 ≤ v i := by
    have hi : w i ≤ m := (hM ⟨i,rfl⟩).trans (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hi ht0.le
    have htc : 0 ≤ t*c := mul_nonneg ht0.le hc.le
    change 0 ≤ (1+t)*c - t*w i
    nlinarith
  have hv1 : (∑ i : I, v i) = 1 := by
    simp only [v,Finset.sum_sub_distrib,← Finset.mul_sum,hcs,hw1]
    ring
  let z := ∑ i, v i • p i
  have hz : z ∈ convexHull ℝ s := mem_convexHull_of_exists_fintype v p hv0 hv1 hp rfl
  have hZ : z = (1+t) • x - t • y := by
    rw [hyw]
    change ∑ i, ((1+t)*c-t*w i) • p i = (1+t) • (∑ i, c • p i) - t • (∑ i, w i • p i)
    simp only [Finset.smul_sum,Finset.sum_sub_distrib,sub_smul,smul_smul]
  have htP : 0 < 1+t := add_pos zero_lt_one ht0
  refine ⟨z,hz,t/(1+t),(1+t)⁻¹,div_pos ht0 htP,inv_pos.mpr htP,?_,?_⟩
  · calc
      t/(1+t) + (1+t)⁻¹ = (t+1)*(1+t)⁻¹ := by
        rw [div_eq_mul_inv,add_mul,one_mul]
      _ = 1 := by rw [add_comm t 1,mul_inv_cancel₀ htP.ne']
  · rw [hZ,smul_sub,smul_smul,inv_mul_cancel₀ htP.ne',one_smul,smul_smul,
      mul_comm ((1+t)⁻¹) t,← div_eq_mul_inv]
    abel

end NativeDelzantVertexCone
