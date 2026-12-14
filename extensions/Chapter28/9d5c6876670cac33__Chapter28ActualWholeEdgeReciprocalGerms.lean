import CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
open CannasHarness.Chapter28ActualVertexMonotoneCoordinates
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem actualGerm_small_positive_basis_step {P : Set E} {q : E}
    (B : Module.Basis κ ℝ E) (hg : ActualFullInwardVertexGerm P q B) (j : κ) :
    ∃ r : ℝ, 0 < r ∧ q+r • B j ∈ P := by
  classical
  obtain ⟨ρ,hρ,hG⟩ := hg
  obtain ⟨r,hr,_,hB⟩ := exists_small_positive_ray_time (B j) ρ hρ
  refine ⟨r,hr,(hG _ hB).mpr ?_⟩
  intro k
  rw [map_smul]
  change 0 ≤ r * B.repr (B j) k
  rw [B.repr_self_apply]
  split_ifs <;> simp [hr.le]

/-- At the opposite endpoint of this same already exposed whole
segment, a genuine local inward basis reads the reverse direction
in exactly one positive coordinate. The zero supporting row is
tested on actual feasible small steps, not on assumed global rays. -/
theorem actualExposedWholeEdge_unique_reverse_axis [Fintype κ] {P : Set E} (hC : Convex ℝ P)
    {p q : E} (hEdge : ActualExposedWholeEdge P p q) (B : Module.Basis κ ℝ E)
    (hQG : ActualFullInwardVertexGerm P q B) :
    ∃! j : κ, ∃ t : ℝ, 0 < t ∧ p = q+t • B j := by
  classical
  obtain ⟨hNe,L,hSup,hF⟩ := hEdge
  have hpF : p ∈ P ∩ {x | L (x-p) = 0} := by
    rw [hF]
    exact left_mem_segment ℝ p q
  have hqF : q ∈ P ∩ {x | L (x-p) = 0} := by
    rw [hF]
    exact right_mem_segment ℝ p q
  have hQEq : L q = L p := by
    have h : L (q-p) = 0 := hqF.2
    rwa [map_sub,sub_eq_zero] at h
  have hShift (d : E) : L (q+d-p) = L d := by
    rw [map_sub,map_add,hQEq,add_sub_cancel_left]
  have hPosCol (j : κ) : 0 ≤ L (B j) := by
    obtain ⟨r,hr,hP⟩ := actualGerm_small_positive_basis_step B hQG j
    have h := hSup (q+r • B j) hP
    rw [hShift,map_smul,smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hr
  let c := fun j : κ => B.repr (p-q) j
  have hc (j : κ) : 0 ≤ c j :=
    actualVertex_inward_coordinates hC hqF.1 hpF.1 B hQG.toInward j
  have hcPos : ∃ j : κ, 0 < c j := by
    by_contra! hn
    have hh : p-q = 0 := by
      apply B.repr.injective
      ext j
      rw [map_zero,Finsupp.zero_apply]
      exact le_antisymm (hn j) (hc j)
    exact hNe (sub_eq_zero.mp hh)
  obtain ⟨j,hj⟩ := hcPos
  have hSum : (∑ k, c k * L (B k)) = 0 := by
    calc
      (∑ k, c k * L (B k)) = L (∑ k, c k • B k) := by
        simp only [map_sum,map_smul,smul_eq_mul]
      _ = L (p-q) := congrArg L (B.sum_repr (p-q))
      _ = 0 := by rw [map_sub,hQEq,sub_self]
  have hTerm : c j * L (B j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hc k) (hPosCol k))).mp hSum j
      (Finset.mem_univ j)
  have hZero : L (B j) = 0 := (mul_eq_zero.mp hTerm).resolve_left hj.ne'
  obtain ⟨r,hr,hPoint⟩ := actualGerm_small_positive_basis_step B hQG j
  have hM : q+r • B j ∈ P ∩ {x | L (x-p) = 0} := by
    refine ⟨hPoint,?_⟩
    change L (q+r • B j-p) = 0
    rw [hShift,map_smul,hZero,smul_zero]
  have hSeg : q+r • B j ∈ segment ℝ q p := by
    rw [segment_symm ℝ q p,← hF]
    exact hM
  rw [segment_eq_image'] at hSeg
  obtain ⟨a,ha,hEq⟩ := hSeg
  have hLine : a • (p-q) = r • B j := add_left_cancel hEq
  have haNe : a ≠ 0 := by
    intro h
    rw [h,zero_smul] at hLine
    exact B.ne_zero j ((smul_eq_zero.mp hLine.symm).resolve_left hr.ne')
  have haPos : 0 < a := lt_of_le_of_ne ha.1 haNe.symm
  have hV : p-q = (r/a) • B j := by
    calc
      p-q = a⁻¹ • (a • (p-q)) := by rw [smul_smul,inv_mul_cancel₀ haNe,one_smul]
      _ = (r/a) • B j := by rw [hLine,smul_smul,div_eq_mul_inv,mul_comm]
  have hBack : p = q+(r/a) • B j := by rw [← hV]; abel
  refine ⟨j,⟨r/a,div_pos hr haPos,hBack⟩,?_⟩
  rintro k ⟨t,_,hK⟩
  by_contra hneq
  have hK' : p-q = t • B k := by rw [hK]; abel
  have hZ := congrArg (fun x : E => B.repr x j) hK'
  change c j = B.repr (t • B k) j at hZ
  rw [map_smul] at hZ
  change c j = t * B.repr (B k) j at hZ
  rw [B.repr_self_apply,if_neg hneq,mul_zero] at hZ
  exact hj.ne' hZ

/-- Same exact exposed edge, with the opposite actual displacement
and a unique reverse coordinate at the other original vertex. -/
theorem actualEndpointGerms_sameWholeEdge_two_positive_axes [Fintype ι] [Fintype κ]
    {P : Set E} (hC : Convex ℝ P) {p q : E} (hp : p ∈ P) (hq : q ∈ P)
    (B : Module.Basis ι ℝ E) (B' : Module.Basis κ ℝ E)
    (hpG : ActualFullInwardVertexGerm P p B) (hqG : ActualFullInwardVertexGerm P q B')
    (i : ι) (s : ℝ) (hs : 0 < s) (hQ : q = p+s • B i) :
    ActualExposedWholeEdge P p q ∧
      (P ∩ {x | actualVertexAxisSupport B i (x-p) = 0} = segment ℝ p q) ∧
      ∃! j : κ, ∃ t : ℝ, 0 < t ∧ p = q+t • B' j ∧ s • B i = -(t • B' j) := by
  obtain ⟨hNe,hL,hF⟩ := actualEndpointGerms_axis_exposes_whole_segment hC hp hq B B' hpG hqG i s hs hQ
  have hEdge : ActualExposedWholeEdge P p q := ⟨hNe,actualVertexAxisSupport B i,hL,hF⟩
  obtain ⟨j,⟨t,ht,hBack⟩,hUnique⟩ := actualExposedWholeEdge_unique_reverse_axis hC hEdge B' hqG
  have hS : q-p = s • B i := by rw [hQ]; abel
  have hT : p-q = t • B' j := by rw [hBack]; abel
  refine ⟨hEdge,hF,j,⟨t,ht,hBack,?_⟩,?_⟩
  · rw [← hS,← hT]
    abel
  · rintro k ⟨u,hu,hK,_⟩
    exact hUnique k ⟨u,hu,hK⟩

#print axioms actualExposedWholeEdge_unique_reverse_axis
#print axioms actualEndpointGerms_sameWholeEdge_two_positive_axes
end CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
