import CannasHarness.Chapter28ActualFiniteHullSupportedProbe
import CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualInwardAxisAttainedEndpoint
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualVertexMonotoneCoordinates
open CannasHarness.Chapter28ActualFiniteHullSupportedProbe
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive small step in the original inward axis need not be
supplied with its opposite endpoint. Its actual finite barycentric
weights select an original vertex on that same positive axis. -/
theorem actualFiniteHull_inwardAxis_attains_existing_vertex [Fintype ι]
    (P : Set E) (V : Finset E) (hHull : P = convexHull ℝ (V : Set E))
    {p : E} (hp : p ∈ P) (B : Module.Basis ι ℝ E)
    (hG : ActualFullInwardVertexGerm P p B) (i : ι) :
    ∃ q ∈ V, ∃ s : ℝ, 0 < s ∧ q = p+s • B i := by
  classical
  have hC : Convex ℝ P := hHull.symm ▸ convex_convexHull ℝ (V : Set E)
  have hV : (V : Set E) ⊆ P := by
    rw [hHull]
    exact subset_convexHull ℝ _
  let L := actualVertexAxisSupport B i
  let T := B.coord i
  have hL0 : L (B i) = 0 := by
    rw [actualVertexAxisSupport_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [B.repr_self_apply,if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
  have hT1 : T (B i) = 1 := by
    simp [T,Module.Basis.coord_apply]
  have hCoords (x : E) (hx : x ∈ P) (j : ι) : 0 ≤ B.repr (x-p) j :=
    actualVertex_inward_coordinates hC hp hx B hG.toInward j
  have hL (x : E) (hx : x ∈ P) : 0 ≤ L (x-p) := by
    rw [actualVertexAxisSupport_apply]
    exact Finset.sum_nonneg fun j _ => hCoords x hx j
  obtain ⟨r,hr,hSmall⟩ := hG
  obtain ⟨t,ht,_,htB⟩ := exists_small_positive_ray_time (B i) r hr
  let x := p+t • B i
  have hxP : x ∈ P := by
    apply (hSmall _ htB).mpr
    intro j
    rw [map_smul]
    change 0 ≤ t * B.repr (B i) j
    rw [B.repr_self_apply]
    split_ifs <;> simp [ht.le]
  have hxD : x-p = t • B i := by dsimp [x]; abel
  have hxL : L (x-p) = 0 := by rw [hxD,map_smul,hL0,smul_zero]
  have hxT : 0 < T (x-p) := by
    rwa [hxD,map_smul,smul_eq_mul,hT1,mul_one]
  obtain ⟨_,_,_,_,q,hq,_,hqL,hqT⟩ :=
    actualFiniteHull_exists_positive_weight_vertex_on_zero_support V p x (hHull ▸ hxP)
      L T (fun y hy => hL y (hV hy)) hxL hxT
  let s := T (q-p)
  have hSum : (∑ j ∈ Finset.univ.erase i, B.repr (q-p) j) = 0 :=
    (actualVertexAxisSupport_apply B i (q-p)).symm.trans hqL
  have hOff (j : ι) (hj : j ≠ i) : B.repr (q-p) j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hCoords q (hV hq) j)).mp hSum j
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  have hD : q-p = s • B i := by
    calc
      q-p = ∑ j, B.repr (q-p) j • B j := (B.sum_repr (q-p)).symm
      _ = s • B i :=
        Finset.sum_eq_single i (fun j _ hj => by rw [hOff j hj,zero_smul])
          (fun h => (h (Finset.mem_univ i)).elim)
  refine ⟨q,hq,s,hqT,?_⟩
  rw [← hD]
  abel

/-- In the literal finite extreme set there is exactly one other
vertex in that positive axis. Distinct possible endpoints cannot
be nested: the earlier one would be inside an original segment.
No second endpoint germ is used to construct this point. -/
theorem actualFiniteHull_inwardAxis_unique_vertex [Fintype ι]
    (P : Set E) (V : Finset E) (hHull : P = convexHull ℝ (V : Set E))
    (hVE : (V : Set E) ⊆ originalRangeExtremePoints P)
    {p : E} (hp : p ∈ P) (B : Module.Basis ι ℝ E)
    (hG : ActualFullInwardVertexGerm P p B) (i : ι) :
    ∃! q : V, ∃ s : ℝ, 0 < s ∧ q.val = p+s • B i := by
  classical
  have hNoNested (a b : V) (s t : ℝ) (hs : 0 < s) (ha : a.val = p+s • B i)
      (hb : b.val = p+t • B i) (hst : s < t) : False := by
    have ht := hs.trans hst
    have hInt : a.val ∈ openSegment ℝ p b.val := by
      rw [openSegment_eq_image']
      refine ⟨s/t,⟨div_pos hs ht,(div_lt_one ht).mpr hst⟩,?_⟩
      change p+(s/t) • (b.val-p) = a.val
      have hD : b.val-p = t • B i := by rw [hb]; abel
      rw [hD,smul_smul,div_mul_cancel₀ _ ht.ne']
      exact ha.symm
    have hExt := hVE a.property
    have hpA : p = a.val := hExt.2 hp (hVE b.property).1 hInt
    have hZ : s • B i = 0 := by
      calc
        s • B i = a.val-p := by rw [ha]; abel
        _ = 0 := sub_eq_zero.mpr hpA.symm
    exact B.ne_zero i ((smul_eq_zero.mp hZ).resolve_left hs.ne')
  obtain ⟨q,hq,s,hs,hqS⟩ := actualFiniteHull_inwardAxis_attains_existing_vertex P V hHull hp B hG i
  refine ⟨⟨q,hq⟩,⟨s,hs,hqS⟩,?_⟩
  rintro a ⟨t,ht,ha⟩
  have hst : s ≤ t := le_of_not_gt (hNoNested a ⟨q,hq⟩ t s ht ha hqS)
  have hts : t ≤ s := le_of_not_gt (hNoNested ⟨q,hq⟩ a s t hs hqS ha)
  apply Subtype.ext
  change a.val = q
  rw [ha,hqS,le_antisymm hts hst]

#print axioms actualFiniteHull_inwardAxis_attains_existing_vertex
#print axioms actualFiniteHull_inwardAxis_unique_vertex
end CannasHarness.Chapter28ActualInwardAxisAttainedEndpoint
