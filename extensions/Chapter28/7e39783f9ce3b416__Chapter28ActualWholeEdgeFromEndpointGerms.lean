import CannasHarness.Chapter28ActualVertexMonotoneGraph
import CannasHarness.Chapter28ActualRangeConeVertexFiniteness

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualVertexMonotoneCoordinates
open CannasHarness.Chapter28ActualVertexMonotoneGraph

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-sided literal local orthant in the given physical basis:
feasible near-centre points and all feasible small directions refer
to the very same set P. -/
def ActualFullInwardVertexGerm (P : Set E) (p : E) (B : Module.Basis ι ℝ E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ d ∈ Metric.ball (0 : E) r,
    (p+d ∈ P ↔ ∀ i : ι, 0 ≤ B.repr d i)

theorem ActualFullInwardVertexGerm.toInward {P : Set E} {p : E} {B : Module.Basis ι ℝ E}
    (hg : ActualFullInwardVertexGerm P p B) : ActualInwardVertexGerm P p B := by
  obtain ⟨r,hr,h⟩ := hg
  refine ⟨r,hr,?_⟩
  intro y hy hyB
  apply (h _ hyB).mp
  rwa [add_comm p (y-p),sub_add_cancel]

/-- An attained endpoint with a genuine inward basis germ is an
extreme point of the entire literal convex carrier. -/
theorem actualFullInwardGerm_mem_extreme [Fintype ι] {P : Set E} (hP : Convex ℝ P)
    {p : E} (hp : p ∈ P) (B : Module.Basis ι ℝ E) (hg : ActualFullInwardVertexGerm P p B) :
    p ∈ originalRangeExtremePoints P := by
  obtain ⟨L,hL⟩ := actualVertex_exists_unique_exposing_covector hP hp B hg.toInward
  refine ⟨hp,?_⟩
  intro x hx y hy he
  obtain ⟨a,b,ha,hb,hab,h⟩ := he
  by_contra hn
  have hxLt : L x < L p := hL x hx hn
  have hyLe : L y ≤ L p := by
    by_cases heq : y = p
    · exact (congrArg L heq).le
    · exact (hL y hy heq).le
  have hEq := congrArg L h
  simp only [map_add,map_smul,smul_eq_mul] at hEq
  have hId : a*L p+b*L p = L p := by rw [← add_mul,hab,one_mul]
  have hLt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxLt ha)
    (mul_le_mul_of_nonneg_left hyLe hb.le)
  linarith

/-- Sum of exactly the physical inward coordinate rows off the chosen
ray, calibrated at the chosen original endpoint. -/
def actualVertexAxisSupport [Fintype ι] (B : Module.Basis ι ℝ E) (i : ι) : E →ₗ[ℝ] ℝ := by
  classical
  exact ∑ j ∈ Finset.univ.erase i, B.coord j

theorem actualVertexAxisSupport_apply [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ E) (i : ι) (d : E) :
    actualVertexAxisSupport B i d = ∑ j ∈ Finset.univ.erase i, B.repr d j := by
  classical
  simp [actualVertexAxisSupport,LinearMap.sum_apply,Module.Basis.coord_apply]

private theorem actualVertexAxisSupport_self [Fintype ι] (B : Module.Basis ι ℝ E) (i : ι) :
    actualVertexAxisSupport B i (B i) = 0 := by
  classical
  rw [actualVertexAxisSupport_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [B.repr_self_apply,if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]

/-- On a genuine convex range, a positive coordinate-axis ray from
one endpoint reaching another true vertex cannot continue past it.
Its whole original exposed face is exactly the segment joining
these specified endpoints, with the physical off-axis support. -/
theorem actualEndpointGerms_axis_exposes_whole_segment [Fintype ι] [Fintype κ]
    {P : Set E} (hC : Convex ℝ P) {p q : E} (hp : p ∈ P) (hq : q ∈ P)
    (B : Module.Basis ι ℝ E) (B' : Module.Basis κ ℝ E)
    (hpG : ActualFullInwardVertexGerm P p B) (hqG : ActualFullInwardVertexGerm P q B')
    (i : ι) (s : ℝ) (hs : 0 < s) (hQ : q = p+s • B i) :
    p ≠ q ∧ (∀ x ∈ P, 0 ≤ actualVertexAxisSupport B i (x-p)) ∧
      P ∩ {x | actualVertexAxisSupport B i (x-p) = 0} = segment ℝ p q := by
  classical
  let L := actualVertexAxisSupport B i
  have hSq : q-p = s • B i := by rw [hQ]; abel
  have hN : p ≠ q := by
    intro h
    have hS : s • B i = 0 := by rw [← hSq, h, sub_self]
    exact B.ne_zero i ((smul_eq_zero.mp hS).resolve_left hs.ne')
  have hqExt := actualFullInwardGerm_mem_extreme hC hq B' hqG
  have hCoords (x : E) (hx : x ∈ P) (j : ι) : 0 ≤ B.repr (x-p) j :=
    actualVertex_inward_coordinates hC hp hx B hpG.toInward j
  have hL (x : E) (hx : x ∈ P) : 0 ≤ L (x-p) := by
    rw [actualVertexAxisSupport_apply]
    exact Finset.sum_nonneg fun j _ => hCoords x hx j
  refine ⟨hN,hL,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hz⟩
    have hz' : ∑ j ∈ Finset.univ.erase i, B.repr (x-p) j = 0 :=
      (actualVertexAxisSupport_apply B i (x-p)).symm.trans hz
    have hOff (j : ι) (hj : j ≠ i) : B.repr (x-p) j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hCoords x hx k)).mp hz' j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    let u := B.repr (x-p) i
    have hu : 0 ≤ u := hCoords x hx i
    have hRay : x-p = u • B i := by
      apply B.repr.injective
      ext j
      rw [map_smul]
      change B.repr (x-p) j = u * B.repr (B i) j
      rw [B.repr_self_apply]
      by_cases hj : i = j
      · subst j
        simp [u]
      · rw [if_neg hj,mul_zero]
        exact hOff j (Ne.symm hj)
    have hX : x = p+u • B i := by rw [← hRay]; abel
    have huS : u ≤ s := by
      by_contra hle
      have hlt := lt_of_not_ge hle
      have hu' : 0 < u := hs.trans hlt
      have hInt : q ∈ openSegment ℝ p x := by
        rw [openSegment_eq_image']
        refine ⟨s/u,⟨div_pos hs hu',(div_lt_one hu').mpr hlt⟩,?_⟩
        change p+(s/u) • (x-p) = q
        rw [hRay,smul_smul,div_mul_cancel₀ _ hu'.ne']
        exact hQ.symm
      exact hN (hqExt.2 hp hx hInt)
    rw [segment_eq_image']
    refine ⟨u/s,⟨div_nonneg hu hs.le,(div_le_one hs).mpr huS⟩,?_⟩
    change p+(u/s) • (q-p) = x
    rw [hSq,smul_smul,div_mul_cancel₀ _ hs.ne']
    exact hX.symm
  · intro hy
    refine ⟨hC.segment_subset hp hq hy,?_⟩
    rw [segment_eq_image'] at hy
    obtain ⟨r,_,rfl⟩ := hy
    change L (p+r • (q-p)-p) = 0
    have hE : p+r • (q-p)-p = r • (q-p) := by abel
    rw [hE,hSq,map_smul,map_smul,actualVertexAxisSupport_self,smul_zero,smul_zero]

#print axioms ActualFullInwardVertexGerm.toInward
#print axioms actualFullInwardGerm_mem_extreme
#print axioms actualVertexAxisSupport_apply
#print axioms actualEndpointGerms_axis_exposes_whole_segment
end CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
