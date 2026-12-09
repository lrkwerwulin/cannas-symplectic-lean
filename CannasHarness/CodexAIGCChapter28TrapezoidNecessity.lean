import CannasHarness.CodexAIGCChapter28TrapezoidObstruction

/-! §28.1 PDF186:b001: genuine integer-slope necessity on the literal
family, without a rationality assumption. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
open Set
namespace CannasHarness.Delzant.Ch28Trapezoid
local notation "V" => Fin 2 → ℝ

theorem slope_integer_of_isDelzant (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h)
    (hd : IsDelzant (region s w h)) : ∃ p : ℤ, s = p ∧ 0 ≤ p := by
  have hwidth := add_pos_of_pos_of_nonneg hw (mul_nonneg hs hh.le)
  let z := lowerCorner s w h
  have hz := (lowerCorner_extreme s w h hs hw hh).1
  obtain ⟨edges,b,hb⟩ := hd.2 z (lowerCorner_extreme s w h hs hw hh)
  let e0 : {e : Set V // IsEdge (region s w h) e ∧ z ∈ e} :=
    ⟨bottomFace s w h,bottomFace_isEdge s w h hh.le hwidth,hz,rfl⟩
  let e1 : {e : Set V // IsEdge (region s w h) e ∧ z ∈ e} :=
    ⟨obliqueFace s w h,obliqueFace_isEdge s w h hs hw.le hh,hz,
      by change w+s*h+s*0 = _; ring⟩
  have hne : edges.symm e0 ≠ edges.symm e1 := by
    intro he
    have he' : bottomFace s w h = obliqueFace s w h :=
      congrArg Subtype.val (edges.symm.injective he)
    have hu : upperCorner w h ∈ obliqueFace s w h := by
      rw [obliqueFace_eq_segment s w h hs hw.le hh]
      exact right_mem_segment ℝ _ _
    rw [← he'] at hu
    exact hh.ne' hu.2
  have hbv : b (edges.symm e0) 1 = 0 := by
    obtain ⟨x,t,hm,ht,hx⟩ := hb (edges.symm e0)
    rw [edges.apply_symm_apply] at hm
    have hx1 : x 1 = 0 := hm.2
    have he := congrFun hx 1
    change x 1 = 0+t*((b (edges.symm e0) 1 : ℤ):ℝ) at he
    rw [hx1,zero_add,eq_comm,mul_eq_zero] at he
    exact_mod_cast (he.resolve_left ht.ne')
  let u := b (edges.symm e1)
  have hu : (u 0 : ℝ)+s*(u 1 : ℝ) = 0 := by
    obtain ⟨x,t,hm,ht,hx⟩ := hb (edges.symm e1)
    rw [edges.apply_symm_apply] at hm
    have hx0 := congrFun hx 0
    have hx1 := congrFun hx 1
    change x 0 = w+s*h+t*(u 0 : ℝ) at hx0
    change x 1 = 0+t*(u 1 : ℝ) at hx1
    have he : x 0+s*x 1=w+s*h := hm.2
    rw [hx0,hx1] at he
    have hm0 : t*((u 0 : ℝ)+s*(u 1 : ℝ))=0 := by linear_combination he
    exact (mul_eq_zero.mp hm0).resolve_left ht.ne'
  have hall (i : Fin 2) : u 1 ∣ b i 1 := by
    have hs' : i = edges.symm e0 ∨ i = edges.symm e1 := by
      revert hne
      generalize edges.symm e0 = a
      generalize edges.symm e1 = c
      fin_cases i <;> fin_cases a <;> fin_cases c <;> decide
    rcases hs' with rfl | rfl
    · rw [hbv]
      exact dvd_zero _
    · exact dvd_rfl
  let e : Fin 2 → ℤ := ![0,1]
  have hre := congrFun (b.sum_repr e) 1
  rw [Fin.sum_univ_two] at hre
  change b.repr e 0 * b 0 1 + b.repr e 1 * b 1 1 = 1 at hre
  have hdvd : u 1 ∣ (1 : ℤ) := hre ▸ dvd_add
    (dvd_mul_of_dvd_right (hall 0) _) (dvd_mul_of_dvd_right (hall 1) _)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hU | hU
  · have he : s = ((-u 0 : ℤ) : ℝ) := by rw [hU] at hu; push_cast; norm_num at hu; linarith
    exact ⟨-u 0,he,by exact_mod_cast (he ▸ hs : (0:ℝ) ≤ ((-u 0 : ℤ):ℝ))⟩
  · have he : s = (u 0 : ℝ) := by rw [hU] at hu; norm_num at hu; linarith
    exact ⟨u 0,he,by exact_mod_cast (he ▸ hs : (0:ℝ) ≤ (u 0 : ℝ))⟩


def leftTop (h : ℝ) : V := ![0,h]
def trapezoidVertices (s w h : ℝ) : Fin 4 → V :=
  ![0,lowerCorner s w h,upperCorner w h,leftTop h]

theorem convex_region (s w h : ℝ) : Convex ℝ (region s w h) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0,hx1,hxh,hxs⟩ := hx
  obtain ⟨hy0,hy1,hyh,hys⟩ := hy
  change 0 ≤ a*x 0+b*y 0 ∧ 0 ≤ a*x 1+b*y 1 ∧ a*x 1+b*y 1 ≤ h ∧
    (a*x 0+b*y 0)+s*(a*x 1+b*y 1) ≤ w+s*h
  refine ⟨add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0),
    add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1), ?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hxh ha,mul_le_mul_of_nonneg_left hyh hb,
      congrArg (fun t : ℝ => t*h) hab]
  · nlinarith [mul_le_mul_of_nonneg_left hxs ha,mul_le_mul_of_nonneg_left hys hb,
      congrArg (fun t : ℝ => t*(w+s*h)) hab]

private theorem rightWall (s w h y : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 ≤ y)
    (hy : y ≤ h) : ![w+s*(h-y),y] ∈ obliqueFace s w h := by
  change (0 ≤ w+s*(h-y) ∧ 0 ≤ y ∧ y ≤ h ∧ w+s*(h-y)+s*y ≤ w+s*h) ∧
    w+s*(h-y)+s*y = w+s*h
  have he : w+s*(h-y)+s*y = w+s*h := by ring
  exact ⟨⟨add_nonneg hw.le (mul_nonneg hs (sub_nonneg.mpr hy)),hh,hy,he.le⟩,he⟩

theorem trapezoid_eq_convexHull_vertices (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    region s w h = convexHull ℝ (range (trapezoidVertices s w h)) := by
  let S := range (trapezoidVertices s w h)
  let C := convexHull ℝ S
  have hv (i : Fin 4) : trapezoidVertices s w h i ∈ C :=
    subset_convexHull ℝ S (mem_range_self i)
  apply subset_antisymm
  · intro x hx
    obtain ⟨hx0,hy0,hyh,hxs⟩ := hx
    let y := x 1
    let W := w+s*(h-y)
    have hp : 0 < W := add_pos_of_pos_of_nonneg hw (mul_nonneg hs (sub_nonneg.mpr hyh))
    have hxw : x 0 ≤ W := by dsimp [W,y]; linarith
    let l : V := ![0,y]
    let r : V := ![W,y]
    have hl : l ∈ C := by
      have he : l = (1-y/h) • (0:V) + (y/h) • leftTop h := by
        funext i
        fin_cases i
        · change 0 = (1-y/h)*0+(y/h)*0
          ring
        · change y = (1-y/h)*0+(y/h)*h
          field_simp
          ring
      rw [he]
      exact convex_convexHull ℝ S (hv 0) (hv 3)
        (sub_nonneg.mpr ((div_le_iff₀ hh).mpr (by simpa using hyh)))
        (div_nonneg hy0 hh.le) (by ring)
    have hr : r ∈ C := by
      have hmem := rightWall s w h y hs hw hy0 hyh
      rw [obliqueFace_eq_segment s w h hs hw.le hh] at hmem
      exact (convex_convexHull ℝ S).segment_subset (hv 1) (hv 2) hmem
    have hxr : x = (1-x 0/W) • l + (x 0/W) • r := by
      funext i
      fin_cases i
      · change x 0 = (1-x 0/W)*0 + (x 0/W)*W
        field_simp
        ring
      · change y = (1-x 0/W)*y + (x 0/W)*y
        ring
    rw [hxr]
    exact convex_convexHull ℝ S hl hr
      (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hxw))) (div_nonneg hx0 hp.le) (by ring)
  · refine convexHull_min ?_ (convex_region s w h)
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · change 0 ≤ (0:ℝ) ∧ 0 ≤ (0:ℝ) ∧ 0 ≤ h ∧ 0+s*0 ≤ w+s*h
      exact ⟨le_rfl,le_rfl,hh.le,by simpa using add_nonneg hw.le (mul_nonneg hs hh.le)⟩
    · exact (lowerCorner_extreme s w h hs hw hh).1
    · change upperCorner w h ∈ region s w h
      exact (show upperCorner w h ∈ obliqueFace s w h from by
        rw [obliqueFace_eq_segment s w h hs hw.le hh]
        exact right_mem_segment ℝ _ _).1
    · change 0 ≤ (0:ℝ) ∧ 0 ≤ h ∧ h ≤ h ∧ 0+s*h ≤ w+s*h
      exact ⟨le_rfl,hh.le,le_rfl,by linarith⟩

theorem trapezoid_isPolytope (s w h : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hh : 0 < h) :
    IsPolytope (region s w h) := by
  classical
  refine ⟨Finset.univ.image (trapezoidVertices s w h),?_,?_⟩
  · exact ⟨trapezoidVertices s w h 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  · rw [trapezoid_eq_convexHull_vertices s w h hs hw hh]
    congr 1
    ext x
    simp

#print axioms trapezoid_isPolytope
#print axioms slope_integer_of_isDelzant
end CannasHarness.Delzant.Ch28Trapezoid
