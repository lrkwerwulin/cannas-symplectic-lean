import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

open Set Filter Topology

namespace CannasHarness.NativeLocalConeGlobal

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def localMinimumGlobal (f : X → E) : Prop :=
  ∀ (l : E →L[ℝ] ℝ) (x : X), (∀ᶠ z in 𝓝 x, l (f x) ≤ l (f z)) →
    ∀ z, l (f x) ≤ l (f z)

def coneNeighborhoodImage (f : X → E) (C : X → Set E) : Prop :=
  ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ W ∈ 𝓝 (f x),
    {z ∈ W | z - f x ∈ C x} ⊆ f '' U

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Separation plus the absence of nonglobal linear local minima implies that
the whole image lies in the translated cone at each of its points. -/
theorem image_sub_in_cone (f : X → E) (C : X → Set E)
    (hnear : ∀ x, ∀ᶠ z in 𝓝 x, f z - f x ∈ C x)
    (hsep : ∀ x v, v ∉ C x → ∃ l : E →L[ℝ] ℝ,
      (∀ z ∈ C x, 0 ≤ l z) ∧ l v < 0)
    (hmin : localMinimumGlobal f) :
    ∀ x y, f y - f x ∈ C x := by
  intro x y
  by_contra h
  obtain ⟨l, hpos, hneg⟩ := hsep x (f y - f x) h
  have hloc : ∀ᶠ z in 𝓝 x, l (f x) ≤ l (f z) := by
    filter_upwards [hnear x] with z hz
    exact sub_nonneg.mp (by simpa only [map_sub] using hpos _ hz)
  exact (not_lt_of_ge (sub_nonneg.mpr (hmin l x hloc y)))
    (by simpa only [map_sub] using hneg)

omit [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- Cone germs and global cone containment imply openness onto the image,
without having to identify the fibers. -/
theorem isOpenMap_rangeFactorization_of_cones (f : X → E) (C : X → Set E)
    (hgerm : coneNeighborhoodImage f C)
    (hglobal : ∀ x y, f y - f x ∈ C x) :
    IsOpenMap (rangeFactorization f) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨W,hW,hsub⟩ := hgerm x U (hU.mem_nhds hx)
  have hn : (Subtype.val : range f → E) ⁻¹' W ∈ 𝓝 (rangeFactorization f x) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  refine mem_of_superset hn ?_
  intro z hz
  obtain ⟨y,hy⟩ := z.property
  obtain ⟨u,hu,he⟩ := hsub ⟨hz, by rw [← hy]; exact hglobal x y⟩
  exact ⟨u,hu,Subtype.ext he⟩

/-- For an already closed image the same hypotheses make every segment
between two image points lie in the image. -/
theorem convex_range_of_cones (f : X → E) (C : X → Set E)
    (hclosed : IsClosed (range f)) (hconv : ∀ x, Convex ℝ (C x))
    (hgerm : coneNeighborhoodImage f C)
    (hglobal : ∀ x y, f y - f x ∈ C x) : Convex ℝ (range f) := by
  apply convex_iff_segment_subset.mpr
  intro a ha b hb
  let S := segment ℝ a b
  have hS : IsPreconnected S := (convex_segment (𝕜 := ℝ) a b).isPreconnected
  let R : Set S := (Subtype.val : S → E) ⁻¹' range f
  have hRclosed : IsClosed R := hclosed.preimage continuous_subtype_val
  have hRopen : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨x,hx⟩ := hz
    obtain ⟨W,hW,hsub⟩ := hgerm x univ Filter.univ_mem
    rw [hx] at hW
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hW) ?_
    intro w hw
    have ha' : a - f x ∈ C x := by obtain ⟨u,rfl⟩ := ha; exact hglobal x u
    have hb' : b - f x ∈ C x := by obtain ⟨u,rfl⟩ := hb; exact hglobal x u
    have hw' : (w : E) - f x ∈ C x := by
      have hseg := (hconv x).segment_subset ha' hb'
      apply hseg
      have hw₀ : (w : E) ∈ segment ℝ a b := w.property
      have h := (mem_segment_translate (𝕜 := ℝ) (-(f x)) (x := (w : E))
        (b := a) (c := b)).2 hw₀
      simpa only [sub_eq_add_neg, add_comm (-(f x))] using h
    exact (image_subset_range f univ) (hsub ⟨hw,hw'⟩)
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hRu : R = univ := (IsClopen.eq_univ ⟨hRclosed,hRopen⟩)
    ⟨⟨a,left_mem_segment ℝ a b⟩,ha⟩
  intro z hz
  have : (⟨z,hz⟩ : S) ∈ R := hRu.symm ▸ mem_univ _
  exact this


/-- A convex closed cone can be separated at any point outside it, with
the separating functional nonnegative on the whole cone. -/
theorem separate_closed_cone [LocallyConvexSpace ℝ E] {C : Set E}
    (hconv : Convex ℝ C) (hclosed : IsClosed C) (hzero : 0 ∈ C)
    (hscale : ∀ (t : ℝ), 0 ≤ t → ∀ v ∈ C, t • v ∈ C)
    {v : E} (hv : v ∉ C) : ∃ l : E →L[ℝ] ℝ,
      (∀ x ∈ C, 0 ≤ l x) ∧ l v < 0 := by
  obtain ⟨l,u,hupper,hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hv
  have hu0 : 0 < u := by simpa using hupper 0 hzero
  refine ⟨-l, ?_, ?_⟩
  · intro x hx
    change 0 ≤ -(l x)
    by_contra! hn
    have hp : 0 < l x := by linarith
    have ht : 0 ≤ (u + 1) / l x := div_nonneg (by linarith) hp.le
    have h := hupper _ (hscale _ ht x hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at h
    linarith
  · change -(l v) < 0
    linarith

/-- Abstract local-to-global step for moment-map convexity. No geometric
normal-form or scalar extremum hypotheses are proved by this step. -/
theorem convex_and_open_of_closed_cone_germs [LocallyConvexSpace ℝ E]
    (f : X → E) (C : X → Set E) (hclosed : IsClosed (range f))
    (hc : ∀ x, Convex ℝ (C x)) (hcc : ∀ x, IsClosed (C x))
    (h0 : ∀ x, 0 ∈ C x)
    (hs : ∀ x (t : ℝ), 0 ≤ t → ∀ v ∈ C x, t • v ∈ C x)
    (hnear : ∀ x, ∀ᶠ y in 𝓝 x, f y - f x ∈ C x)
    (hgerm : coneNeighborhoodImage f C) (hmin : localMinimumGlobal f) :
    Convex ℝ (range f) ∧ IsOpenMap (rangeFactorization f) := by
  have hglobal := image_sub_in_cone f C hnear (fun x _ hv =>
    separate_closed_cone (hc x) (hcc x) (h0 x) (hs x) hv) hmin
  exact ⟨convex_range_of_cones f C hclosed hc hgerm hglobal,
    isOpenMap_rangeFactorization_of_cones f C hgerm hglobal⟩

end CannasHarness.NativeLocalConeGlobal
