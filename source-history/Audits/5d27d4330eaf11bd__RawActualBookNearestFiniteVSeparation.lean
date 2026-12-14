import CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
noncomputable section

open Set Module
namespace RawActualBookNearestFiniteVSeparation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
open CannasHarness.Chapter28ActualBookNearestPointSeparation
open CannasHarness.Chapter28ActualBookSignedRadialBallMark
open CannasHarness.Chapter28ActualBookNearestFiniteVHalfspaceLabels

local notation "K" => Fin 2
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "c" => actualBookMomentCoordinates 2
local notation "D" => actualBookCoordinateSquaredDistance

private theorem fin_one_ne_zero : (1 : K) ≠ 0 := by decide

private def vector (a b : ℝ) : V := (c).symm fun i ↦ if i=0 then a else b

private theorem coord (a b : ℝ) (i : K) : c (vector a b) i = (if i=0 then a else b) :=
  congrFun ((c).apply_symm_apply _) i

private theorem diag_read (t : ℝ) (i : K) : c (vector t t) i = t := by
  rw [coord,ite_self]

private theorem diag_line (t : ℝ) :
    (1-t) • vector 0 0 + t • vector 2 2 = vector (2*t) (2*t) := by
  apply (c).injective
  funext i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag_read]
  ring

private def diagonalInput : Set V := {vector 0 0, vector 2 2}
private def carrier := convexHull ℝ diagonalInput
private def center := vector 1 1
private def outside := vector 2 0

private theorem actual_diagonal_mem (x : V) (hx : x ∈ carrier) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = vector (2*t) (2*t) := by
  rw [carrier,diagonalInput,convexHull_pair,segment_eq_image] at hx
  obtain ⟨t,ht,hEq⟩ := hx
  exact ⟨t,ht,hEq.symm.trans (diag_line t)⟩

private theorem center_mem : center ∈ carrier := by
  rw [carrier,diagonalInput,convexHull_pair,segment_eq_image]
  refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  change (1-1/2) • vector 0 0 + (1/2 : ℝ) • vector 2 2 = center
  rw [diag_line]
  norm_num [center]

private theorem true_outside : outside ∉ carrier := by
  intro h
  obtain ⟨t,_,ht⟩ := actual_diagonal_mem outside h
  have h0 := congrArg (fun x : V ↦ c x 0) ht
  have h1 := congrArg (fun x : V ↦ c x 1) ht
  simp only [outside,coord,ite_true,if_neg fin_one_ne_zero] at h0 h1
  linarith

private theorem energy_diagonal (s : ℝ) :
    D outside (vector s s) = (2-s)^2+(0-s)^2 := by
  unfold actualBookCoordinateSquaredDistance
  rw [Fin.sum_univ_two]
  simp only [outside,map_sub,Pi.sub_apply,diag_read,coord,ite_true,if_neg fin_one_ne_zero]

private theorem center_minimizes : IsMinOn (D outside) carrier center := by
  apply isMinOn_iff.mpr
  intro x hx
  obtain ⟨t,_,rfl⟩ := actual_diagonal_mem x hx
  rw [center,energy_diagonal,energy_diagonal]
  nlinarith only [sq_nonneg (2*t-1)]

private theorem center_not_vertex : center ∉ carrier.extremePoints ℝ := by
  intro hc
  let a := vector 0 0
  let b := vector 2 2
  have ha : a ∈ carrier := subset_convexHull ℝ _ (mem_insert _ _)
  have hb : b ∈ carrier := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_singleton _))
  have hseg : center ∈ openSegment ℝ a b := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    have h := diag_line (1/2)
    norm_num [a,b,center] at h ⊢
    exact h
  have he := hc.2 ha hb hseg
  have h := congrArg (fun x : V ↦ c x 0) he
  norm_num [a,center,diag_read] at h

/-- Literal finite-V tilted segment: the exact original minimizing
point is not a vertex, its physical read supports the entire Q,
and its positive gap is two. No H presentation enters this RAW. -/
theorem raw_actual_finite_v_diagonal_nearest_not_vertex_and_strict_gap :
    center ∈ carrier ∧ center ∉ carrier.extremePoints ℝ ∧ outside ∉ carrier ∧
    IsMinOn (D outside) carrier center ∧
    (∀ x ∈ carrier, x (c (outside-center)) ≤ center (c (outside-center))) ∧
    outside (c (outside-center))-center (c (outside-center)) = 2 := by
  refine ⟨center_mem,center_not_vertex,true_outside,center_minimizes,
    actualBookNearestPoint_support (convex_convexHull ℝ diagonalInput) outside center center_mem center_minimizes,?_⟩
  change (outside-center) (c (outside-center)) = 2
  rw [actualBookCoordinateSquaredDistance_read,center,energy_diagonal]
  norm_num

local notation "K0" => Fin 0
local notation "V0" => ((K0 → ℝ) →L[ℝ] ℝ)
local notation "Z0" => (K0 → ℤ)
private abbrev zeroHull (z : V0) := convexHull ℝ ({z} : Set V0)
private def B0 (z : V0) : ↥((zeroHull z).extremePoints ℝ) → Basis K0 ℤ Z0 :=
  fun _ ↦ Pi.basisFun ℤ K0

private theorem zero_signed (z : V0) (v : ↥((zeroHull z).extremePoints ℝ)) :
    ActualBookLiteralSignedRadialCone (zeroHull z) v.val (B0 z v) := by
  intro d
  constructor
  · intro _ i
    exact i.elim0
  · intro _
    refine ⟨1,one_pos,?_⟩
    have he : v.val+(1:ℝ) • d = v.val := (actualBookMomentCoordinates 0).injective
      (funext fun i ↦ i.elim0)
    rw [he]
    exact extremePoints_subset v.property

private def zeroLabels (z : V0) : Finset (Z0 × ℝ) :=
  actualBookFullDedupNormalBounds
    (actualBookFiniteV_trueVertices_finite {z} (finite_singleton z)) (B0 z)

/-- Rank-zero literal finite-V corollary with no fictitious rows.
The original hull is exactly the halfspace carrier of the actual
deduplicated labels, which here are empty. -/
theorem raw_actual_rank_zero_finite_v_labels_are_empty (z : V0) :
    zeroLabels z = ∅ ∧ zeroHull z =
      finiteHalfspacePolytope (realRow ∘ Prod.fst) Prod.snd (zeroLabels z) := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_,?_⟩
  · intro ℓ hℓ
    obtain ⟨_,i,_⟩ := (mem_actualBookFullDedupNormalBounds
      (actualBookFiniteV_trueVertices_finite {z} (finite_singleton z)) (B0 z) ℓ).mp hℓ
    exact i.elim0
  · exact actualBookFiniteVFullDedupNormalBounds_carrier {z}
      (finite_singleton z) ⟨z,mem_singleton z⟩ (B0 z) (zero_signed z)

#print axioms raw_actual_finite_v_diagonal_nearest_not_vertex_and_strict_gap
#print axioms raw_actual_rank_zero_finite_v_labels_are_empty
end RawActualBookNearestFiniteVSeparation
