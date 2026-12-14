import CannasHarness.Chapter28ActualInwardAxisAttainedEndpoint

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
open CannasHarness.Chapter28ActualInwardAxisAttainedEndpoint

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recenter the same original exposing covector at the opposite
endpoint. Its original zero face and segment are unchanged. -/
theorem actualExposedWholeEdge_symm {P : Set E} {p q : E}
    (h : ActualExposedWholeEdge P p q) : ActualExposedWholeEdge P q p := by
  obtain ⟨hNe,L,hL,hF⟩ := h
  have hq : q ∈ P ∩ {x | L (x-p) = 0} := by
    rw [hF]
    exact right_mem_segment ℝ p q
  have hQ : L q = L p := by
    have hq' : L (q-p) = 0 := hq.2
    rwa [map_sub,sub_eq_zero] at hq'
  have hShift (x : E) : L (x-q) = L (x-p) := by rw [map_sub,map_sub,hQ]
  refine ⟨hNe.symm,L,fun x hx => (hShift x).symm ▸ hL x hx,?_⟩
  rw [← segment_symm ℝ p q,← hF]
  ext x
  simp only [mem_inter_iff,mem_setOf_eq,hShift]

/-- There are no unlisted endpoints hidden in an exposed full
segment: either endpoint is a true open-segment extreme point
of the same original carrier. -/
theorem actualExposedWholeEdge_target_extreme {P : Set E} {p q : E}
    (h : ActualExposedWholeEdge P p q) : q ∈ originalRangeExtremePoints P := by
  obtain ⟨hNe,L,hSup,hF⟩ := h
  have hqF : q ∈ P ∩ {x | L (x-p) = 0} := by
    rw [hF]
    exact right_mem_segment ℝ p q
  have hLq : L (q-p) = 0 := hqF.2
  refine ⟨hqF.1,?_⟩
  intro x hx y hy hz
  obtain ⟨a,b,ha,hb,hab,hEq⟩ := hz
  have hW : a • (x-p)+b • (y-p) = q-p := by
    calc
      a • (x-p)+b • (y-p) = (a • x+b • y)-(a • p+b • p) := by
        simp only [smul_sub]
        abel
      _ = q-p := by rw [hEq,← add_smul,hab,one_smul]
  have hE : a*L (x-p)+b*L (y-p) = 0 := by
    simpa only [map_add,map_smul,smul_eq_mul,hLq] using congrArg L hW
  have hx0 : L (x-p) = 0 := by
    by_contra hn
    have hXP : 0 < L (x-p) := lt_of_le_of_ne (hSup x hx) (Ne.symm hn)
    linarith [mul_pos ha hXP,mul_nonneg hb.le (hSup y hy)]
  have hy0 : L (y-p) = 0 := by
    by_contra hn
    have hYP : 0 < L (y-p) := lt_of_le_of_ne (hSup y hy) (Ne.symm hn)
    linarith [mul_pos hb hYP,mul_nonneg ha.le (hSup x hx)]
  have hxSeg : x ∈ segment ℝ q p := by
    rw [segment_symm ℝ q p,← hF]
    exact ⟨hx,hx0⟩
  have hySeg : y ∈ segment ℝ q p := by
    rw [segment_symm ℝ q p,← hF]
    exact ⟨hy,hy0⟩
  rw [segment_eq_image'] at hxSeg hySeg
  obtain ⟨s,hs,hXs⟩ := hxSeg
  obtain ⟨t,ht,hYt⟩ := hySeg
  have hD : a • x+b • y = q+(a*s+b*t) • (p-q) := by
    calc
      a • x+b • y = (a+b) • q+(a*s+b*t) • (p-q) := by
        rw [← hXs,← hYt]
        simp only [smul_add,smul_smul,add_smul]
        abel
      _ = _ := by rw [hab,one_smul]
  have hZ : (a*s+b*t) • (p-q) = 0 :=
    add_left_cancel ((hD.symm.trans hEq).trans (add_zero q).symm)
  have hCoeff : a*s+b*t = 0 := (smul_eq_zero.mp hZ).resolve_right (sub_ne_zero.mpr hNe)
  have hs0 : s = 0 := by
    by_contra hn
    have hsPos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hn)
    linarith [mul_pos ha hsPos,mul_nonneg hb.le ht.1]
  simpa only [hs0,zero_smul,add_zero] using hXs.symm

/-- The genuine inward axes at p and the exposed whole-edge
neighbors of p in the original range correspond bijectively. The
opposite endpoint is selected from the actual finite hull, and both
its positive axis and opposite signed displacement are certified. -/
theorem actualFiniteHull_real_exposed_neighbors [Fintype ι]
    (P : Set E) (V : Finset E) (hHull : P = convexHull ℝ (V : Set E))
    (hV : (V : Set E) = originalRangeExtremePoints P) (B : V → Module.Basis ι ℝ E)
    (hG : ∀ v : V, ActualFullInwardVertexGerm P v.val (B v)) (p : V) :
    ∃ e : ι ≃ {q : E // ActualExposedWholeEdge P p.val q},
      ∀ i : ι, ∃ (q : V) (s : ℝ), (e i).val = q.val ∧ 0 < s ∧
        q.val = p.val+s • B p i ∧
        ∃! j : ι, ∃ t : ℝ, 0 < t ∧ p.val = q.val+t • B q j ∧ s • B p i = -(t • B q j) := by
  classical
  have hC : Convex ℝ P := hHull.symm ▸ convex_convexHull ℝ (V : Set E)
  have hExt (v : V) : v.val ∈ originalRangeExtremePoints P := hV ▸ v.property
  have hSet : (V : Set E) ⊆ originalRangeExtremePoints P := fun _ hv => hV ▸ hv
  have hAxis (i : ι) :
      ∃! q : V, ∃ s : ℝ, 0 < s ∧ q.val = p.val+s • B p i :=
    actualFiniteHull_inwardAxis_unique_vertex P V hHull hSet (hExt p).1 (B p) (hG p) i
  have hExists (i : ι) : ∃ q : V, ∃ s : ℝ, 0 < s ∧ q.val = p.val+s • B p i :=
    (hAxis i).exists
  choose Q hQ using hExists
  have hEdge (i : ι) : ActualExposedWholeEdge P p.val (Q i).val := by
    obtain ⟨s,hs,he⟩ := hQ i
    exact (actualEndpointGerms_sameWholeEdge_two_positive_axes hC (hExt p).1 (hExt (Q i)).1
      (B p) (B (Q i)) (hG p) (hG (Q i)) i s hs he).1
  let f : ι → {q : E // ActualExposedWholeEdge P p.val q} := fun i => ⟨(Q i).val,hEdge i⟩
  have hI : Injective f := by
    intro i j h
    have hVal : (Q i).val = (Q j).val :=
      congrArg (fun v : {q : E // ActualExposedWholeEdge P p.val q} => v.val) h
    obtain ⟨k,_,hK⟩ := actualExposedWholeEdge_unique_reverse_axis hC
      (actualExposedWholeEdge_symm (hEdge i)) (B p) (hG p)
    exact (hK i (hQ i)).trans (hK j (hVal.symm ▸ hQ j)).symm
  have hS : Surjective f := by
    intro q
    have hq : q.val ∈ (V : Set E) := hV.symm ▸ actualExposedWholeEdge_target_extreme q.property
    let q' : V := ⟨q.val,hq⟩
    obtain ⟨i,hI',_⟩ := actualExposedWholeEdge_unique_reverse_axis hC
      (actualExposedWholeEdge_symm q.property) (B p) (hG p)
    obtain ⟨v,_,hUnique⟩ := hAxis i
    have hh : Q i = q' := (hUnique (Q i) (hQ i)).trans (hUnique q' hI').symm
    have hVal : (Q i).val = q'.val := congrArg (fun v : V => v.val) hh
    exact ⟨i,Subtype.ext hVal⟩
  let e := Equiv.ofBijective f ⟨hI,hS⟩
  refine ⟨e,fun i => ?_⟩
  obtain ⟨s,hs,he⟩ := hQ i
  refine ⟨Q i,s,rfl,hs,he,?_⟩
  exact (actualEndpointGerms_sameWholeEdge_two_positive_axes hC (hExt p).1 (hExt (Q i)).1
    (B p) (B (Q i)) (hG p) (hG (Q i)) i s hs he).2.2

#print axioms actualExposedWholeEdge_symm
#print axioms actualExposedWholeEdge_target_extreme
#print axioms actualFiniteHull_real_exposed_neighbors
end CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull
