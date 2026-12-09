import CannasHarness.CodexAIGCChapter29NativeHirzebruchLevel

/-! The actual image has exactly the four-vertex convex presentation
printed in Homework 22.3, including the rectangle at n=0. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

open Set
open scoped Topology

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzVertices (n : ℕ) : Set (ℝ × ℝ) :=
  {(0,0),((n:ℝ)+1,0),(0,1),(1,1)}

theorem hirzTrapezoid_convex (n : ℕ) : Convex ℝ (hirzTrapezoid n) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨hu1,hu2,hu3,hu4⟩ := hu
  obtain ⟨hv1,hv2,hv3,hv4⟩ := hv
  change 0 ≤ a*u.1+b*v.1 ∧ 0 ≤ a*u.2+b*v.2 ∧ a*u.2+b*v.2 ≤ 1 ∧
    a*u.1+b*v.1+(n:ℝ)*(a*u.2+b*v.2) ≤ (n:ℝ)+1
  refine ⟨add_nonneg (mul_nonneg ha hu1) (mul_nonneg hb hv1),
    add_nonneg (mul_nonneg ha hu2) (mul_nonneg hb hv2),?_,?_⟩
  · have H₁ := mul_le_mul_of_nonneg_left hu3 ha
    have H₂ := mul_le_mul_of_nonneg_left hv3 hb
    linarith only [H₁,H₂,hab]
  · have H₁ := mul_le_mul_of_nonneg_left hu4 ha
    have H₂ := mul_le_mul_of_nonneg_left hv4 hb
    nlinarith only [H₁,H₂,hab,congrArg (fun t : ℝ ↦ t*((n:ℝ)+1)) hab]

theorem hirzVertices_subset_trapezoid (n : ℕ) : hirzVertices n ⊆ hirzTrapezoid n := by
  intro p hp
  rcases hp with hp | hp | hp | hp
  all_goals subst p
  all_goals change 0 ≤ _ ∧ 0 ≤ _ ∧ _ ≤ 1 ∧ _ ≤ (n:ℝ)+1
  all_goals norm_num
  all_goals linarith [show (0:ℝ) ≤ n by positivity]

/-- Exact equality with the original printed hull, not a drawing or
a different rescaled trapezoid. -/
theorem hirzTrapezoid_eq_convexHull (n : ℕ) :
    hirzTrapezoid n = convexHull ℝ (hirzVertices n) := by
  apply Subset.antisymm _ (convexHull_min (hirzVertices_subset_trapezoid n) (hirzTrapezoid_convex n))
  intro p hp
  obtain ⟨hpX,hpY,hpY',hpD⟩ := hp
  let y := p.2
  let d := (n:ℝ)+1-(n:ℝ)*y
  have hD : 0 < d := by
    have hd : (n:ℝ)*y ≤ n := mul_le_of_le_one_right (by positivity) hpY'
    dsimp only [d]
    linarith only [hd]
  have hXd : p.1 ≤ d := by
    dsimp only [d,y]
    linarith only [hpD]
  let t := p.1 / d
  have ht₁ : 0 ≤ t := div_nonneg hpX hD.le
  have ht₂ : t ≤ 1 := (div_le_iff₀ hD).mpr (by simpa only [one_mul] using hXd)
  have htd : t*d = p.1 := div_mul_cancel₀ _ hD.ne'
  let C := convexHull ℝ (hirzVertices n)
  have hC : Convex ℝ C := convex_convexHull _ _
  have h00 : (0,0) ∈ C := subset_convexHull _ _ (by simp [hirzVertices])
  have hN0 : ((n:ℝ)+1,0) ∈ C := subset_convexHull _ _ (by simp [hirzVertices])
  have h01 : (0,1) ∈ C := subset_convexHull _ _ (by simp [hirzVertices])
  have h11 : (1,1) ∈ C := subset_convexHull _ _ (by simp [hirzVertices])
  have hL : (t*((n:ℝ)+1),0) ∈ C := by
    have h := hC h00 hN0 (sub_nonneg.mpr ht₂) ht₁ (show 1-t+t=1 by ring)
    change ((1-t)*0+t*((n:ℝ)+1),(1-t)*0+t*0) ∈ C at h
    simpa only [mul_zero,zero_add,add_zero] using h
  have hU : (t,1) ∈ C := by
    have h := hC h01 h11 (sub_nonneg.mpr ht₂) ht₁ (show 1-t+t=1 by ring)
    change ((1-t)*0+t*1,(1-t)*1+t*1) ∈ C at h
    simpa only [mul_zero,mul_one,zero_add,sub_add_cancel] using h
  have h := hC hL hU (sub_nonneg.mpr hpY') hpY (show 1-y+y=1 by ring)
  have he : p = (1-y) • (t*((n:ℝ)+1),0) + y • (t,1) := by
    apply Prod.ext
    · change p.1 = (1-y)*(t*((n:ℝ)+1))+y*t
      have hpoly : t*d = (1-y)*(t*((n:ℝ)+1))+y*t := by
        dsimp only [d]
        ring
      exact htd.symm.trans hpoly
    · change y = (1-y)*0+y*1
      ring
  rw [he]
  exact h

theorem hirzQuotientMoment_range_printed (n : ℕ) :
    range (hirzQuotientMoment n) = convexHull ℝ (hirzVertices n) :=
  (hirzQuotientMoment_range n).trans (hirzTrapezoid_eq_convexHull n)

end CannasHarness.Delzant.Ch29Hirzebruch
