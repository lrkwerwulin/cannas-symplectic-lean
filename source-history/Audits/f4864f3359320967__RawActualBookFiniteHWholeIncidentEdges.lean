import CannasHarness.Chapter28ActualBookFiniteHIncidentMarksToGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
noncomputable section

open Set Module
namespace RawActualBookFiniteHWholeIncidentEdges
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter28ActualBookFiniteActiveCompactSection
open CannasHarness.Chapter28ActualBookFiniteActiveRayFace
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookFiniteHIncidentMarksToGerm
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookExplicitVertexRadius

local notation "K" => Fin 1
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
private def col : K → ℤ := fun _ ↦ 1
private def rows (i : Bool) : K → ℤ := if i then col else -col
private def bounds (i : Bool) : ℝ := if i then 2 else 0
private def probe : V := ContinuousLinearMap.proj (0 : K)
private def eval (x : V) : ℝ := x (realRow col)
private def carrier : Set V :=
  finiteHalfspacePolytope (realRow ∘ rows) bounds Finset.univ

private theorem row_false : realRow (rows false) = -realRow col := by
  funext i
  simp [rows,col,realRow]

private theorem row_true : realRow (rows true) = realRow col := rfl

private theorem eval_probe : eval probe = 1 := by
  simp [eval,probe,realRow,col]

private theorem eval_smul (t : ℝ) (x : V) : eval (t • x) = t * eval x := rfl

private theorem point_expanded (x : V) : x = eval x • probe := by
  ext y
  have hy : y = y 0 • realRow col := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [realRow,col]
  calc
    x y = x (y 0 • realRow col) := congrArg x hy
    _ = (eval x • probe) y := by
      rw [map_smul]
      change y 0 * eval x = eval x * y 0
      exact mul_comm _ _

private theorem carrier_mem (x : V) : x ∈ carrier ↔ 0 ≤ eval x ∧ eval x ≤ 2 := by
  constructor
  · intro hx
    have hN : x (realRow (rows false)) ≤ bounds false := hx false (Finset.mem_univ false)
    have hP : x (realRow (rows true)) ≤ bounds true := hx true (Finset.mem_univ true)
    rw [row_false,map_neg] at hN
    exact ⟨neg_nonpos.mp hN,hP⟩
  · rintro ⟨hn,hp⟩ i _
    change x (realRow (rows i)) ≤ bounds i
    cases i
    · rw [row_false,map_neg]
      exact neg_nonpos.mpr hn
    · exact hp

private def actualA : ActualPrimitiveFacetPresentation K Bool carrier where
  indices := Finset.univ
  rows := rows
  bounds := bounds
  carrier := rfl
  witness := by
    intro i _
    cases i
    · refine ⟨-probe,?_,?_⟩
      · rw [row_false,map_neg]
        change 0 < -(-eval probe)
        rw [neg_neg]
        rw [eval_probe]
        norm_num
      · intro j _ hj
        cases j
        · exact (hj rfl).elim
        · rw [row_true]
          change -eval probe ≤ 2
          rw [eval_probe]
          norm_num
    · refine ⟨(3 : ℝ) • probe,?_,?_⟩
      · rw [row_true]
        change 2 < eval ((3 : ℝ) • probe)
        rw [eval_smul,eval_probe]
        norm_num
      · intro j _ hj
        cases j
        · rw [row_false,map_neg]
          change -eval ((3 : ℝ) • probe) ≤ 0
          rw [eval_smul,eval_probe]
          norm_num
        · exact (hj rfl).elim
  unitReadout := by
    intro i _
    refine ⟨rows i,?_⟩
    cases i <;> simp [rows,col]

private theorem q_is_extreme : (0 : V) ∈ carrier.extremePoints ℝ := by
  refine (mem_extremePoints_iff_left).mpr ⟨(carrier_mem 0).mpr (by norm_num [eval]),?_⟩
  intro x hx y hy hxy
  obtain ⟨a,b,ha,hb,_,he⟩ := hxy
  have hx0 := ((carrier_mem x).mp hx).1
  have hy0 := ((carrier_mem y).mp hy).1
  have he' := congrArg eval he
  change a * eval x+b * eval y = 0 at he'
  have heZ : eval x = 0 := by
    by_contra hne
    have hp := mul_pos ha (lt_of_le_of_ne hx0 (fun h ↦ hne h.symm))
    have hnn := mul_nonneg hb.le hy0
    linarith
  calc
    x = eval x • probe := point_expanded x
    _ = 0 := by rw [heZ,zero_smul]

private def far : V := (2 : ℝ) • probe

private theorem carrier_exact : carrier = segment ℝ (0 : V) far := by
  ext x
  rw [carrier_mem,segment_eq_image']
  simp only [sub_zero,zero_add]
  constructor
  · intro hx
    refine ⟨eval x/2,⟨div_nonneg hx.1 (by norm_num),(div_le_one (by norm_num)).mpr hx.2⟩,?_⟩
    change (eval x/2) • far = x
    rw [far,smul_smul,div_mul_cancel₀ _ (by norm_num)]
    exact (point_expanded x).symm
  · rintro ⟨t,ht,rfl⟩
    change 0 ≤ eval (t • far) ∧ eval (t • far) ≤ 2
    rw [far,eval_smul,eval_smul,eval_probe,mul_one]
    exact ⟨mul_nonneg ht.1 (by norm_num),by linarith [ht.2]⟩

private theorem carrier_compact : IsCompact carrier := by
  rw [carrier_exact,segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private theorem actual_norm_ray_extreme : probe ∈ (actualBookFiniteActiveSection actualA 0).extremePoints ℝ := by
  have hActive : actualBookActiveRows actualA (0 : V) = {false} := by
    ext i
    rw [mem_actualBookActiveRows]
    cases i <;> norm_num [actualA,bounds]
  have hHeight (x : V) : actualBookFiniteActiveHeight actualA 0 x = eval x := by
    rw [actualBookFiniteActiveHeight_eval,hActive,Finset.sum_singleton]
    change -x (realRow (rows false)) = eval x
    rw [row_false,map_neg,neg_neg]
    rfl
  refine (mem_extremePoints_iff_left).mpr ⟨⟨?_,?_⟩,?_⟩
  · apply (actualBookActiveRadial_iff_positiveStep actualA 0 (extremePoints_subset q_is_extreme) probe).mpr
    refine ⟨1,one_pos,?_⟩
    rw [zero_add,one_smul,carrier_mem,eval_probe]
    norm_num
  · change actualBookFiniteActiveHeight actualA 0 probe = 1
    rw [hHeight,eval_probe]
  · intro x hx _ _ _
    have he : actualBookFiniteActiveHeight actualA 0 x = 1 := hx.2
    rw [hHeight] at he
    calc
      x = eval x • probe := point_expanded x
      _ = probe := by rw [he,one_smul]

/-- Actual input with two literal primitive finite rows. At its
true vertex the entire longest nonnegative ray ends at height two. -/
theorem raw_rank_one_finite_h_true_farthest_edge :
    actualBookFiniteActiveRayFace actualA 0 probe = segment ℝ (0 : V) far ∧
    ActualBookWholeIncidentEdge carrier 0 (segment ℝ (0 : V) far) ∧
    far ∈ carrier.extremePoints ℝ ∧
    IsGreatest {s : ℝ | 0 ≤ s ∧ (0 : V)+s • probe ∈ carrier} 2 := by
  obtain ⟨t,_,hSeg,hEdge,hExt,hMax⟩ :=
    actualBookFiniteActiveExtremeDirection_wholeEdge actualA carrier_compact 0 probe
      q_is_extreme actual_norm_ray_extreme
  have ht2 : t ≤ 2 := by
    have h := ((carrier_mem _).mp hMax.1.2).2
    simpa only [zero_add,eval_smul,eval_probe,mul_one] using h
  have h2t : 2 ≤ t := hMax.2 ⟨by norm_num,by
    rw [zero_add,carrier_mem,eval_smul,eval_probe,mul_one]
    norm_num⟩
  have he := ht2.antisymm h2t
  subst t
  rw [zero_add,←far] at hSeg hExt
  exact ⟨hSeg,hSeg ▸ hEdge,hExt,hMax⟩

private def B : Basis K ℤ (K → ℤ) := Pi.basisFun ℤ K

private theorem integer_edge_direction (i : K) : actualBookIntegralEdgeCovector B i = probe := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  let c := actualBookMomentCoordinates 1
  have he : c (actualBookIntegralEdgeCovector B 0) = actualIntegerVectorCast (B 0) :=
    c.apply_symm_apply _
  have hn := congrArg (fun v : K → ℝ ↦ v 0) he
  have hrow : Pi.basisFun ℝ K 0 = realRow col := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [Pi.basisFun_apply,realRow,col]
  change actualBookMomentCoordinates 1 (actualBookIntegralEdgeCovector B 0) 0 =
    actualIntegerVectorCast (B 0) 0 at hn
  rw [actualBookMomentCoordinates_eval,hrow] at hn
  have h1 : eval (actualBookIntegralEdgeCovector B 0) = 1 := by
    simpa [B,actualIntegerVectorCast,Pi.basisFun_apply,eval] using hn
  calc
    actualBookIntegralEdgeCovector B 0 = eval (actualBookIntegralEdgeCovector B 0) • probe := point_expanded _
    _ = probe := by rw [h1,one_smul]

private theorem complete_incidence :
    ActualBookFiniteHCompleteIntegerIncidence carrier 0 B (fun _ ↦ 2) := by
  refine ⟨fun _ ↦ by norm_num,fun E ↦ ?_⟩
  constructor
  · intro hE
    obtain ⟨x,y,hxy,rfl⟩ := hE.2.1
    have hx := hE.1.subset (left_mem_segment ℝ x y)
    have hy := hE.1.subset (right_mem_segment ℝ x y)
    have hhx := (carrier_mem x).mp hx
    have hhy := (carrier_mem y).mp hy
    have hVal : eval x ≠ eval y := by
      intro hn
      exact hxy ((point_expanded x).trans ((congrArg (fun c : ℝ ↦ c • probe) hn).trans
        (point_expanded y).symm))
    let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
    have hz : z ∈ segment ℝ x y := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    have hzval : eval z = (eval x+eval y)/2 := by
      change (1/2 : ℝ) * eval x+(1/2 : ℝ) * eval y = _
      ring
    have hz1 : 0 < eval z / 2 := by
      by_contra! hn
      apply hVal
      linarith [hhx.1,hhy.1]
    have hz2 : eval z / 2 < 1 := by
      by_contra! hn
      apply hVal
      linarith [hhx.2,hhy.2]
    have hOpen : z ∈ openSegment ℝ (0 : V) far := by
      rw [openSegment_eq_image']
      refine ⟨eval z / 2,⟨hz1,hz2⟩,?_⟩
      change (0:V)+(eval z/2) • (far-0) = z
      rw [sub_zero,zero_add,far,smul_smul,div_mul_cancel₀ _ (by norm_num)]
      exact (point_expanded z).symm
    have h0 : (0 : V) ∈ carrier := extremePoints_subset q_is_extreme
    have hf : far ∈ carrier := carrier_exact.symm ▸ right_mem_segment ℝ (0 : V) far
    have hA := hE.1.left_mem_of_mem_openSegment h0 hf hz hOpen
    have hB := hE.1.right_mem_of_mem_openSegment h0 hf hz hOpen
    refine ⟨0,?_⟩
    rw [integer_edge_direction,zero_add,←far]
    exact (hE.1.subset.trans (le_of_eq carrier_exact)).antisymm
      ((convex_segment (𝕜 := ℝ) x y).segment_subset hA hB)
  · rintro ⟨i,rfl⟩
    rw [integer_edge_direction,zero_add,←far]
    exact raw_rank_one_finite_h_true_farthest_edge.2.1

/-- Full incident marking is independently verified for the
literal interval, and feeds the exact radius with the true length. -/
theorem raw_rank_one_finite_h_complete_edge_feeds_book_germ :
    0 < actualBookVertexBallRadius B (fun _ ↦ 2) ∧
    ∀ x ∈ Metric.ball (0 : V) (actualBookVertexBallRadius B (fun _ ↦ 2)),
      x ∈ carrier ↔ ∀ i : K,
        x (actualBookPrimitiveOutwardVector B i) ≤ (0 : V) (actualBookPrimitiveOutwardVector B i) :=
  actualBookFiniteH_completeIntegerIncidence_toExactVertexBall actualA carrier_compact 0 q_is_extreme
    B (fun _ ↦ 2) complete_incidence

#print axioms raw_rank_one_finite_h_true_farthest_edge
#print axioms raw_rank_one_finite_h_complete_edge_feeds_book_germ
end RawActualBookFiniteHWholeIncidentEdges
