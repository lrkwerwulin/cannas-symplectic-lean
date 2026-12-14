import CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation
import Mathlib.LinearAlgebra.Basis.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24200000
noncomputable section

open Set Module
namespace RawActualBookFiniteVWholeEdgeWithoutH
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookPhysicalRadialDirections
open CannasHarness.Chapter28ActualBookFiniteVOriginalWholeEdge
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels
open CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation

local notation "K" => Fin 1
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "c" => actualBookMomentCoordinates 1

private def point (s : ℝ) : V := (c).symm (fun _ ↦ s)
private def read (x : V) : ℝ := c x 0

private theorem point_read (s : ℝ) : read (point s) = s :=
  congrFun ((c).apply_symm_apply _) 0

private theorem read_ext {x y : V} (h : read x = read y) : x=y := by
  apply (c).injective
  funext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  exact h

private theorem read_smul (a : ℝ) (x : V) : read (a • x)=a*read x := by
  simp only [read,map_smul,Pi.smul_apply,smul_eq_mul]

private theorem read_add (x y : V) : read (x+y)=read x+read y := by
  simp only [read,map_add,Pi.add_apply]

private theorem point_zero : point 0=0 := by
  apply read_ext
  rw [point_read]
  simp [read]

private def X : Set V := {point 0,point 2}
private def Q : Set V := convexHull ℝ X
private theorem x_finite : X.Finite := (finite_singleton _).insert _
private theorem x_nonempty : X.Nonempty := ⟨point 0,mem_insert _ _⟩
private theorem Q_segment : Q=segment ℝ (point 0) (point 2) := by
  rw [Q,X,convexHull_pair]

private theorem low_mem : point 0∈Q := Q_segment.symm ▸ left_mem_segment ℝ (point 0) (point 2)
private theorem high_mem : point 2∈Q := Q_segment.symm ▸ right_mem_segment ℝ (point 0) (point 2)

private theorem line_mem (x : V) : x∈Q ↔ 0≤read x ∧ read x≤2 := by
  rw [Q_segment,segment_eq_image']
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 0≤read (point 0+t • (point 2-point 0)) ∧ read (point 0+t • (point 2-point 0))≤2
    rw [point_zero,zero_add,sub_zero,read_smul,point_read]
    exact ⟨mul_nonneg ht.1 (by norm_num),by linarith only [ht.2]⟩
  · rintro ⟨h0,h2⟩
    refine ⟨read x/2,⟨div_nonneg h0 (by norm_num),(div_le_one (by norm_num)).mpr h2⟩,?_⟩
    apply read_ext
    change read (point 0+(read x/2) • (point 2-point 0))=read x
    rw [point_zero,zero_add,sub_zero,read_smul,point_read,div_mul_cancel₀ _ (by norm_num)]

private theorem line_open {x : V} (h0 : 0<read x) (h2 : read x<2) :
    x∈openSegment ℝ (point 0) (point 2) := by
  rw [openSegment_eq_image']
  refine ⟨read x/2,⟨by linarith,by linarith⟩,?_⟩
  apply read_ext
  change read (point 0+(read x/2) • (point 2-point 0))=read x
  rw [point_zero,zero_add,sub_zero,read_smul,point_read,div_mul_cancel₀ _ (by norm_num)]

private theorem vertices_are_ends (q : V) : q∈Q.extremePoints ℝ ↔ read q=0 ∨ read q=2 := by
  constructor
  · intro h
    by_cases h0 : read q=0
    · exact Or.inl h0
    by_cases h2 : read q=2
    · exact Or.inr h2
    exfalso
    have hI := (line_mem q).mp (extremePoints_subset h)
    have he := h.2 low_mem high_mem
      (line_open (lt_of_le_of_ne hI.1 (fun x ↦ h0 x.symm)) (lt_of_le_of_ne hI.2 h2))
    exact h0 ((congrArg read he).symm.trans (point_read 0))
  · intro hEnd
    have hq : q∈Q := (line_mem q).mpr (by rcases hEnd with h|h <;> rw [h] <;> norm_num)
    refine (mem_extremePoints_iff_left).mpr ⟨hq,?_⟩
    rintro a ha b hb ⟨r,s,hr,hs,hrs,he⟩
    have hA := (line_mem a).mp ha
    have hB := (line_mem b).mp hb
    have hv := congrArg read he
    rw [read_add,read_smul,read_smul] at hv
    apply read_ext
    rcases hEnd with hq|hq
    · rw [hq] at hv ⊢
      by_contra hne
      have h1 := mul_pos hr (lt_of_le_of_ne hA.1 (fun z ↦ hne z.symm))
      linarith only [hv,h1,mul_nonneg hs.le hB.1]
    · rw [hq] at hv ⊢
      by_contra hne
      have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne hA.2 hne) hr
      have h2 := mul_le_mul_of_nonneg_left hB.2 hs.le
      linarith only [hv,h1,h2,hrs]

private theorem whole_edge_eq_carrier {q : V} {F : Set V}
    (hF : ActualBookWholeIncidentEdge Q q F) : F=Q := by
  obtain ⟨hEx,⟨x,y,hxy,rfl⟩,_⟩ := hF
  have hX := (line_mem x).mp (hEx.subset (left_mem_segment ℝ x y))
  have hY := (line_mem y).mp (hEx.subset (right_mem_segment ℝ x y))
  let z := (1/2 : ℝ) • x+(1/2 : ℝ) • y
  have hz : z∈segment ℝ x y := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hZ : read z = (read x+read y)/2 := by
    dsimp only [z]
    rw [read_add,read_smul,read_smul]
    ring
  have hDifferent : read x≠read y := fun h ↦ hxy (read_ext h)
  have hz0 : 0<read z := by
    by_contra! h
    apply hDifferent
    linarith only [h,hZ,hX.1,hY.1]
  have hz2 : read z<2 := by
    by_contra! h
    apply hDifferent
    linarith only [h,hZ,hX.2,hY.2]
  have hzOpen := line_open hz0 hz2
  have hL := hEx.left_mem_of_mem_openSegment low_mem high_mem hz hzOpen
  have hR := hEx.right_mem_of_mem_openSegment low_mem high_mem hz hzOpen
  apply Subset.antisymm hEx.subset
  rw [Q_segment]
  exact (convex_segment (𝕜:=ℝ) x y).segment_subset hL hR

private def B (v : ↥(Q.extremePoints ℝ)) : Basis K ℤ Z :=
  if read v.val=0 then Pi.basisFun ℤ K else (Pi.basisFun ℤ K).unitsSMul (fun _ ↦ -1)

private theorem read_inward (v : ↥(Q.extremePoints ℝ)) :
    read (actualBookIntegralEdgeCovector (B v) 0) = if read v.val=0 then (1:ℝ) else -1 := by
  change c ((c).symm (actualIntegerVectorCast (B v 0))) 0 = _
  rw [(c).apply_symm_apply]
  by_cases h0 : read v.val=0 <;>
    simp [B,h0,actualIntegerVectorCast,Pi.basisFun_apply,Basis.unitsSMul_apply,Units.smul_def]

private theorem vertex_whole_segment (v : ↥(Q.extremePoints ℝ)) (i : K) :
    segment ℝ v.val (v.val+(2:ℝ) • actualBookIntegralEdgeCovector (B v) i)=Q := by
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  rcases (vertices_are_ends v.val).mp v.property with h0|h2
  · have hv0 : v.val=point 0 := read_ext (h0.trans (point_read 0).symm)
    have hE : v.val+(2:ℝ) • actualBookIntegralEdgeCovector (B v) 0 = point 2 := by
      apply read_ext
      rw [read_add,read_smul,read_inward,h0,point_read]
      norm_num
    rw [hE,hv0,←Q_segment]
  · have hv2 : v.val=point 2 := read_ext (h2.trans (point_read 2).symm)
    have hE : v.val+(2:ℝ) • actualBookIntegralEdgeCovector (B v) 0 = point 0 := by
      apply read_ext
      rw [read_add,read_smul,read_inward,h2,point_read]
      norm_num
    rw [hE,hv2,segment_symm ℝ (point 2) (point 0),←Q_segment]

private theorem original_complete_edges (v : ↥(Q.extremePoints ℝ)) :
    ActualBookFiniteHCompleteIntegerIncidence Q v.val (B v) (fun _ ↦ 2) := by
  refine ⟨fun _ ↦ by norm_num,fun F ↦ ?_⟩
  constructor
  · intro hF
    exact ⟨0,(whole_edge_eq_carrier hF).trans (vertex_whole_segment v 0).symm⟩
  · rintro ⟨i,rfl⟩
    rw [vertex_whole_segment v i]
    refine ⟨IsExtreme.rfl,⟨point 0,point 2,?_,Q_segment⟩,extremePoints_subset v.property⟩
    intro he
    have hh := congrArg read he
    rw [point_read,point_read] at hh
    norm_num at hh

private theorem low_ext : point 0∈Q.extremePoints ℝ :=
  (vertices_are_ends (point 0)).mpr (Or.inl (point_read 0))

/-- A literal positive direction of the original finite hull detects
an actual whole edge. No H rows, local cone, or selection witness
are assumed by the test. -/
theorem raw_actual_original_finite_v_positive_direction_detects_whole_edge :
    ∃ (u : V) (t : ℝ), 0<t ∧ point 0≠point 0+t • u ∧
      IsExtreme ℝ Q (segment ℝ (point 0) (point 0+t • u)) ∧
      0<read (point 0+t • u-point 0) := by
  let ν := Pi.basisFun ℝ K 0
  have hD : point 1∈actualBookPhysicalRadialDirections Q (point 0) := by
    refine ⟨2,by norm_num,(line_mem _).mpr ?_⟩
    rw [read_add,read_smul,point_read,point_read]
    norm_num
  have hF : 0<point 1 ν := by
    change 0<point 1 (Pi.basisFun ℝ K 0)
    rw [←actualBookMomentCoordinates_eval]
    change 0<read (point 1)
    rw [point_read]
    exact one_pos
  obtain ⟨u,t,ht,hne,hEx,hP⟩ :=
    exists_actualBookFiniteV_wholeExposedIncidentEdge_positive X x_finite (point 0) low_ext ν (point 1) hD hF
  refine ⟨u,t,ht,hne,hEx,?_⟩
  rw [←actualBookMomentCoordinates_eval] at hP
  exact hP

/-- Actual complete incidence for both endpoints of the literal
finite-V line is proved independently above, and alone supplies
the output native presentation and all original vertex marks. -/
theorem raw_actual_original_finite_v_complete_edges_require_no_H :
    let A := actualBookFiniteV_completeEdges_nativePrimitivePresentation X x_finite x_nonempty
      B (fun _ _ ↦ 2) original_complete_edges
    A.indices = actualBookFullDedupNormalBounds (actualBookFiniteV_trueVertices_finite X x_finite) B ∧
    ∀ q∈Q.extremePoints ℝ, ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices q :=
  ⟨rfl,actualBookFiniteV_completeEdges_has_nativeVertexMarks X x_finite x_nonempty
    B (fun _ _ ↦ 2) original_complete_edges⟩

#print axioms raw_actual_original_finite_v_positive_direction_detects_whole_edge
#print axioms raw_actual_original_finite_v_complete_edges_require_no_H
end RawActualBookFiniteVWholeEdgeWithoutH
