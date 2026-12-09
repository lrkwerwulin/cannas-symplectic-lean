import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import NativeDelzantExtremeFiniteHull
import NativeDelzantFiniteBarycenter
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact exhaustion of all original nonempty facets of a full-dimensional
finite convex hull by a finite system of actual supporting rows. The
existence of these rows from the integral edge data is a separate input
to this generic theorem (Cannas da Silva Theorem 28.2). -/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
open Set
namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original geometric notion uses a nonempty face of codimension one. -/
def NonemptyFacet (P F : Set E) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ P F ∧ F.Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ E

/-- The actual equality face cut out by the given supporting row. -/
def equalityFace (P : Set E) (L : E → ℝ) (c : ℝ) : Set E :=
  {x ∈ P | L x = c}

private theorem continue_from_interior {P : Set E} {x : E} (hx : x ∈ interior P) (y : E) :
    ∃ z ∈ P, x ∈ openSegment ℝ y z := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t := ε / (‖x-y‖+1)
  have hD : 0 < ‖x-y‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have ht : 0 < t := div_pos hε hD
  have htd : t*(‖x-y‖+1) = ε := div_mul_cancel₀ _ hD.ne'
  let z := x + t • (x-y)
  have hz : z ∈ P := by
    apply hBall
    rw [Metric.mem_ball,dist_eq_norm]
    have he : z-x = t • (x-y) := by
      dsimp [z]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.le]
    linarith only [show t*‖x-y‖ + t = ε by simpa only [mul_add,mul_one] using htd,ht]
  have ht' : 0 < 1+t := add_pos zero_lt_one ht
  refine ⟨z,hz,t/(1+t),(1+t)⁻¹,div_pos ht ht',inv_pos.mpr ht',?_,?_⟩
  · calc
      t/(1+t) + (1+t)⁻¹ = (t+1)*(1+t)⁻¹ := by rw [div_eq_mul_inv,add_mul,one_mul]
      _ = 1 := by rw [add_comm t 1,mul_inv_cancel₀ ht'.ne']
  · have he : z = (1+t) • x-t • y := by
      dsimp [z]
      rw [add_smul,one_smul,smul_sub]
      abel
    rw [he,smul_sub,smul_smul,inv_mul_cancel₀ ht'.ne',one_smul,smul_smul,
      mul_comm ((1+t)⁻¹) t,← div_eq_mul_inv]
    abel

/-- An extreme subset containing an ambient interior point is the whole set. -/
theorem extreme_eq_of_mem_interior {P F : Set E} (hF : IsExtreme ℝ P F)
    {x : E} (hx : x ∈ F) (hix : x ∈ interior P) : F = P := by
  refine Subset.antisymm hF.subset (fun y hy ↦ ?_)
  obtain ⟨z,hz,hseg⟩ := continue_from_interior hix y
  exact hF.left_mem_of_mem_openSegment hy hz hx hseg

/-- Every geometrically defined nonempty facet is exactly a row equality
face; no additional closedness, relative interior, or face-list hypothesis
is imposed on the tested facet. -/
theorem exists_row_eq_nonemptyFacet [FiniteDimensional ℝ E] {I : Type*} [Finite I]
    {s : Set E} (hs : s.Finite)
    (hSpan : vectorSpan ℝ (convexHull ℝ s) = ⊤)
    (L : I → E → ℝ) (c : I → ℝ) (hL : ∀ i, Continuous (L i))
    (hP : {x | ∀ i, L i x ≤ c i} = convexHull ℝ s)
    (hRow : ∀ i, NonemptyFacet (convexHull ℝ s) (equalityFace (convexHull ℝ s) (L i) (c i)))
    (F : Set E) (hF : NonemptyFacet (convexHull ℝ s) F) :
    ∃ i, F = equalityFace (convexHull ℝ s) (L i) (c i) := by
  have hFh := convexExtreme_eq_hull_generators hs hF.1 hF.2.1
  have hFS : (s ∩ F).Nonempty :=
    convexHull_nonempty_iff.1 (hFh ▸ hF.2.2.1)
  obtain ⟨x,hx,hCont⟩ := exists_barycenter_with_continuation (hs.inter_of_left F) hFS
  have hxF : x ∈ F := hFh.symm ▸ hx
  have hxP := hF.2.1.subset hxF
  have hContF (y : E) (hy : y ∈ affineSpan ℝ F) : ∃ z ∈ F, x ∈ openSegment ℝ y z := by
    rw [hFh,affineSpan_convexHull] at hy
    obtain ⟨z,hz,hseg⟩ := hCont y hy
    exact ⟨z,hFh.symm ▸ hz,hseg⟩
  have hneq : F ≠ convexHull ℝ s := by
    intro h
    have hh := hF.2.2.2
    rw [h,hSpan,finrank_top] at hh
    omega
  have hactive : ∃ i, c i ≤ L i x := by
    by_contra! hh
    let U := ⋂ i, (L i) ⁻¹' Iio (c i)
    have hUo : IsOpen U := isOpen_iInter_of_finite
      (fun i ↦ isOpen_Iio.preimage (hL i))
    have hxU : x ∈ U := mem_iInter.mpr hh
    have hUP : U ⊆ convexHull ℝ s := by
      rw [← hP]
      exact fun y hy i ↦ (show L i y < c i from mem_iInter.mp hy i).le
    have hxIn := mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (hUo.mem_nhds hxU) hUP)
    exact hneq (extreme_eq_of_mem_interior hF.2.1 hxF hxIn)
  obtain ⟨i,hi⟩ := hactive
  let Q := equalityFace (convexHull ℝ s) (L i) (c i)
  have hxLe : ∀ j, L j x ≤ c j := by
    exact show x ∈ _ from hP.symm ▸ hxP
  have hxQ : x ∈ Q := ⟨hxP,le_antisymm (hxLe i) hi⟩
  have hQ : NonemptyFacet (convexHull ℝ s) Q := hRow i
  have hFQ : F ⊆ Q := by
    intro y hy
    obtain ⟨z,hz,hseg⟩ := hContF y (subset_affineSpan ℝ F hy)
    exact hQ.2.1.left_mem_of_mem_openSegment (hF.2.1.subset hy) (hF.2.1.subset hz) hxQ hseg
  have hRank : Module.finrank ℝ (vectorSpan ℝ F) = Module.finrank ℝ (vectorSpan ℝ Q) :=
    Nat.add_right_cancel (hF.2.2.2.trans hQ.2.2.2.symm)
  have hdir : (affineSpan ℝ F).direction = (affineSpan ℝ Q).direction := by
    rw [direction_affineSpan,direction_affineSpan]
    exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hFQ) hRank
  have hAff : affineSpan ℝ F = affineSpan ℝ Q :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
      ⟨x,subset_affineSpan ℝ F hxF⟩ (affineSpan_mono ℝ hFQ)
  refine ⟨i,Subset.antisymm hFQ (fun y hy ↦ ?_)⟩
  obtain ⟨z,hz,hseg⟩ := hContF y (hAff.symm ▸ subset_affineSpan ℝ Q hy)
  exact hF.2.1.left_mem_of_mem_openSegment (hQ.2.1.subset hy) (hF.2.1.subset hz) hxF hseg

/-- The original nonempty facet type is actually finite. -/
theorem finite_nonemptyFacets_of_rows [FiniteDimensional ℝ E] {I : Type*} [Finite I]
    {s : Set E} (hs : s.Finite) (hSpan : vectorSpan ℝ (convexHull ℝ s) = ⊤)
    (L : I → E → ℝ) (c : I → ℝ) (hL : ∀ i, Continuous (L i))
    (hP : {x | ∀ i, L i x ≤ c i} = convexHull ℝ s)
    (hRow : ∀ i, NonemptyFacet (convexHull ℝ s) (equalityFace (convexHull ℝ s) (L i) (c i))) :
    Finite {F : Set E // NonemptyFacet (convexHull ℝ s) F} := by
  let f (i : I) : {F : Set E // NonemptyFacet (convexHull ℝ s) F} :=
    ⟨equalityFace (convexHull ℝ s) (L i) (c i),hRow i⟩
  have hsur : Function.Surjective f := by
    intro ⟨F,hF⟩
    obtain ⟨i,hi⟩ := exists_row_eq_nonemptyFacet hs hSpan L c hL hP hRow F hF
    exact ⟨i,Subtype.ext hi.symm⟩
  exact Finite.of_surjective f hsur

end NativeDelzantVertexCone
