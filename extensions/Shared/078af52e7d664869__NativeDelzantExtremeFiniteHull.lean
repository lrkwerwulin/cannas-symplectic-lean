import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-! A convex extreme set of a finite polytope is the finite hull of the
original generators it contains. This is a combinatorial ingredient for
the exact facet-exhaustion step of Delzant existence (Thm. 28.2). -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A generator with positive actual convex weight lies in an extreme set
which contains the resultant point. -/
private theorem mem_extreme_of_positive_convex_weight {s : Finset E} {F : Set E}
    (hF : IsExtreme ℝ (convexHull ℝ (s : Set E)) F)
    {x : E} (hx : x ∈ F) (w : E → ℝ) (w₀ : ∀ y ∈ s, 0 ≤ w y)
    (w₁ : ∑ y ∈ s, w y = 1) (hX : ∑ y ∈ s, w y • y = x)
    {u : E} (hu : u ∈ s) (huPos : 0 < w u) : u ∈ F := by
  classical
  let t := s.erase u
  have ht : t ⊆ s := Finset.erase_subset _ _
  have hrest : (∑ y ∈ t, w y) = 1-w u := by
    apply eq_sub_of_add_eq
    exact (Finset.sum_erase_add s w hu).trans w₁
  have hrest0 : 0 ≤ 1-w u := by
    rw [← hrest]
    exact Finset.sum_nonneg (fun y hy ↦ w₀ y (ht hy))
  by_cases hEq : w u = 1
  · have hz : (∑ y ∈ t, w y) = 0 := by rw [hrest,hEq,sub_self]
    have hzer (y : E) (hy : y ∈ t) : w y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z hz' ↦ w₀ z (ht hz'))).1 hz y hy
    have hv : (∑ y ∈ t, w y • y) = 0 := by
      exact Finset.sum_eq_zero (fun y hy ↦ by rw [hzer y hy,zero_smul])
    have huX : u = x := by
      calc
        u = (∑ y ∈ t, w y • y) + w u • u := by rw [hv,hEq,one_smul,zero_add]
        _ = _ := (Finset.sum_erase_add s (fun y ↦ w y • y) hu).trans hX
    rw [huX]
    exact hx
  have hden : 0 < 1-w u := lt_of_le_of_ne hrest0 (fun hh ↦ hEq (by linarith))
  let z := ∑ y ∈ t, (w y / (1-w u)) • y
  have hz : z ∈ convexHull ℝ (t : Set E) := by
    apply (Finset.mem_convexHull').2
    refine ⟨fun y ↦ w y / (1-w u),fun y hy ↦ div_nonneg (w₀ y (ht hy)) hden.le,?_,rfl⟩
    simp only [div_eq_mul_inv,← Finset.sum_mul,hrest,mul_inv_cancel₀ hden.ne']
  have hsmall : (t : Set E) ⊆ (s : Set E) := fun y hy ↦ ht hy
  have hseg : x ∈ openSegment ℝ u z := by
    refine ⟨w u,1-w u,huPos,hden,by ring,?_⟩
    have hz' : (1-w u) • z = ∑ y ∈ t, w y • y := by
      unfold z
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [smul_smul,mul_comm (1-w u) (w y / (1-w u)), div_mul_cancel₀ _ hden.ne']
    rw [hz',add_comm]
    exact (Finset.sum_erase_add s (fun y ↦ w y • y) hu).trans hX
  exact hF.left_mem_of_mem_openSegment (subset_convexHull ℝ _ hu)
    (convexHull_mono hsmall hz) hx hseg

/-- An arbitrary nonempty or empty convex extreme subset of a finite
convex hull is exactly the convex hull of the finite generating points
which lie in it. Thus no closure assumption on the chosen extreme set
and no use of pre-listed facets enters. -/
theorem convexExtreme_eq_hull_generators {s : Set E} (hs : s.Finite) {F : Set E}
    (hF : Convex ℝ F) (hExt : IsExtreme ℝ (convexHull ℝ s) F) :
    F = convexHull ℝ (s ∩ F) := by
  classical
  let t := hs.toFinset
  have hts : (t : Set E) = s := hs.coe_toFinset
  let u := t.filter (fun y ↦ y ∈ F)
  have hu : (u : Set E) = s ∩ F := by
    ext y
    simp [u,t]
  apply Subset.antisymm _ (convexHull_min inter_subset_right hF)
  intro x hx
  have hxH : x ∈ convexHull ℝ (t : Set E) := by rw [hts]; exact hExt.subset hx
  have hEt : IsExtreme ℝ (convexHull ℝ (t : Set E)) F := by rwa [hts]
  obtain ⟨w,w₀,w₁,hX⟩ := (Finset.mem_convexHull').1 hxH
  have hz (y : E) (hy : y ∈ t) (hyF : y ∉ F) : w y = 0 := by
    apply le_antisymm _ (w₀ y hy)
    by_contra! h
    exact hyF (mem_extreme_of_positive_convex_weight hEt hx w w₀ w₁ hX hy h)
  have huv : u ⊆ t := Finset.filter_subset _ _
  rw [← hu]
  apply (Finset.mem_convexHull').2
  refine ⟨w,fun y hy ↦ w₀ y (huv hy),?_,?_⟩
  · exact (Finset.sum_subset huv
      (fun y hy hyu ↦ hz y hy (fun h ↦ hyu (Finset.mem_filter.mpr ⟨hy,h⟩)))).trans w₁
  · exact (Finset.sum_subset huv (fun y hy hyu ↦ by
      rw [hz y hy (fun h ↦ hyu (Finset.mem_filter.mpr ⟨hy,h⟩)),zero_smul])).trans hX

end NativeDelzantVertexCone
