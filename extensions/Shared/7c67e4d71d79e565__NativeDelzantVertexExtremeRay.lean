import NativeDelzantVertexCone
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! An extreme normalized ray of a genuine finite convex hull gives a
genuine convex extreme edge of that hull. This supplies the pre-facet
vertex geometry for the realization branch of Cannas da Silva Thm. 28.2. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal face cut out by an oriented ray at the proposed vertex. -/
def rayCut (s : Set E) (p u : E) : Set E :=
  {x ∈ convexHull ℝ s | ∃ r : ℝ, 0 ≤ r ∧ x-p = r • u}

private theorem translated_combo (a b : ℝ) (ha : a+b=1) (p x y : E) :
    (a • x + b • y)-p = a • (x-p) + b • (y-p) := by
  rw [smul_sub,smul_sub]
  calc
    _ = (a • x + b • y) - (a • p + b • p) := by rw [← add_smul,ha,one_smul]
    _ = _ := by abel

theorem convex_rayCut (s : Set E) (p u : E) : Convex ℝ (rayCut s p u) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,rx,hrx,hxe⟩ := hx
  obtain ⟨hy,ry,hry,hye⟩ := hy
  refine ⟨convex_convexHull ℝ s hx hy ha hb hab,a*rx+b*ry,
    add_nonneg (mul_nonneg ha hrx) (mul_nonneg hb hry),?_⟩
  rw [translated_combo a b hab,hxe,hye,smul_smul,smul_smul,add_smul]

/-- Extremality of a point of the true normalized section forces every
endpoint of a segment crossing its ray to lie on the same ray. -/
theorem isExtreme_rayCut (s : Set E) (p : E) (L : E →L[ℝ] ℝ)
    (hL : ∀ z ∈ s \ {p}, 0 < L (z-p)) {u : E}
    (hu : u ∈ (normalizedSection s p L).extremePoints ℝ) :
    IsExtreme ℝ (convexHull ℝ s) (rayCut s p u) := by
  refine ⟨fun _ h ↦ h.1,?_⟩
  intro x hx y hy z hz hzxy
  obtain ⟨r,hr,hzr⟩ := hz.2
  obtain ⟨a,b,ha,hb,hab,he⟩ := hzxy
  have hcomb : z-p = a • (x-p) + b • (y-p) := by
    rw [← he,translated_combo a b hab]
  refine ⟨hx,?_⟩
  by_cases hxp : x=p
  · exact ⟨0,le_rfl,by simp [hxp]⟩
  by_cases hyp : y=p
  · have hr' : r • u = a • (x-p) := by simpa [hyp,hzr] using hcomb
    use a⁻¹*r, mul_nonneg (inv_nonneg.mpr ha.le) hr
    calc
      x-p = a⁻¹ • (a • (x-p)) := by simp [smul_smul,ha.ne']
      _ = (a⁻¹*r) • u := by rw [← hr',smul_smul]
  have hxn := normalize_nonzero_vertex_direction s p L hL x hx hxp
  have hyn := normalize_nonzero_vertex_direction s p L hL y hy hyp
  have huL : L u = 1 := height_one_on_section s p L hL u hu.1
  let cx := L (x-p)
  let cy := L (y-p)
  have hsum : a*cx+b*cy = r := by
    have oncomb := congrArg L hcomb
    simpa [cx,cy,hzr,map_smul,smul_eq_mul,huL] using oncomb.symm
  have hr' : 0 < r := hsum ▸ add_pos (mul_pos ha hxn.1) (mul_pos hb hyn.1)
  let u₁ := cx⁻¹ • (x-p)
  let u₂ := cy⁻¹ • (y-p)
  have hw : a*cx/r + b*cy/r = 1 := by rw [← add_div,hsum,div_self hr'.ne']
  have hcoef (k t : ℝ) (ht : t ≠ 0) : k*t/r*t⁻¹ = r⁻¹*k := by
    calc
      _ = (r⁻¹*k)*(t*t⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [mul_inv_cancel₀ ht,mul_one]
  have huu : (a*cx/r) • u₁ + (b*cy/r) • u₂ = u := by
    calc
      _ = r⁻¹ • (a • (x-p) + b • (y-p)) := by
        simp only [u₁,u₂,smul_add,smul_smul,hcoef a cx hxn.1.ne',hcoef b cy hyn.1.ne']
      _ = r⁻¹ • (z-p) := congrArg (fun w : E ↦ r⁻¹ • w) hcomb.symm
      _ = u := by rw [hzr,smul_smul,inv_mul_cancel₀ hr'.ne',one_smul]
  have heq : u₁ = u := hu.2 hxn.2 hyn.2
    ⟨a*cx/r,b*cy/r,div_pos (mul_pos ha hxn.1) hr',div_pos (mul_pos hb hyn.1) hr',hw,huu⟩
  refine ⟨cx,hxn.1.le,?_⟩
  calc
    x-p = cx • u₁ := by
      change x-p = cx • (cx⁻¹ • (x-p))
      rw [smul_smul,mul_inv_cancel₀ (show cx ≠ 0 from hxn.1.ne'),one_smul]
    _ = _ := congrArg (fun w : E ↦ cx • w) heq

/-- The actual affine span of this ray face is the one-dimensional
direction span, not a nominal dimension or supplied equality. -/
theorem rayCut_vectorSpan_eq {s : Set E} {p : E}
    (hp : p ∈ convexHull ℝ s) (L : E →L[ℝ] ℝ)
    (hL : ∀ z ∈ s \ {p}, 0 < L (z-p)) {u : E}
    (hu : u ∈ (normalizedSection s p L).extremePoints ℝ) :
    vectorSpan ℝ (rayCut s p u) = ℝ ∙ u := by
  have hpF : p ∈ rayCut s p u := ⟨hp,0,le_rfl,by simp⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ hpF]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨r,_,hqu⟩ := hq.2
    change q-p ∈ ℝ ∙ u
    rw [hqu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton u))
  · apply Submodule.span_le.mpr
    intro w hw
    obtain rfl : w = u := hw
    obtain ⟨q,hq,rfl⟩ := extremePoints_convexHull_subset hu
    have hqF : q ∈ rayCut s p ((L (q-p))⁻¹ • (q-p)) := by
      refine ⟨subset_convexHull ℝ s hq.1,L (q-p),(hL q hq).le,?_⟩
      rw [smul_smul,mul_inv_cancel₀ (hL q hq).ne',one_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q,hqF,rfl⟩)

end NativeDelzantVertexCone
