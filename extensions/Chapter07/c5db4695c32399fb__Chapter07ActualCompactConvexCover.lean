import CannasHarness.Chapter07ActualConvexCoverLocalPrimitives

/-! Actual subordinate nested Euclidean balls around any compact set.
This is an ambient convex cover, not a blanket good-cover theorem for
an arbitrary manifold. It supplies the genuine local data needed after
an independently established neighborhood retraction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ActualCompactConvexCover
variable {E : Type} [NormedAddCommGroup E]

/-- Smaller interiors cover K; the larger closed balls remain inside W. -/
structure NestedConvexCover (K W : Set E) where
  index : Type
  finiteIndex : Fintype index
  center : index→E
  radius : index→ℝ
  radius_pos : ∀i,0<radius i
  outer_inside : ∀i,closedBall (center i) (radius i)⊆W
  inner_cover : K⊆⋃i,ball (center i) (radius i/2)

theorem exists_actual_compact_nested_convex_cover (K W : Set E)
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W) :
    Nonempty (NestedConvexCover K W) := by
  classical
  have hR (x : K) : ∃ r : ℝ,0<r ∧ ball (x : E) r⊆W :=
    Metric.isOpen_iff.mp hW x (hKW x.property)
  choose r hr hW' using hR
  let V : K→Set E := fun x=>ball (x : E) (r x/4)
  have hV : K⊆⋃x,V x := by
    intro x hx
    exact mem_iUnion_of_mem ⟨x,hx⟩ (mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num)))
  obtain ⟨I,hI⟩:=hK.elim_finite_subcover V (fun _=>isOpen_ball) hV
  let C : NestedConvexCover K W :=
    { index := I
      finiteIndex := inferInstance
      center := fun x=>(x.1 : E)
      radius := fun x=>r x.1/2
      radius_pos := fun x=>half_pos (hr x.1)
      outer_inside := fun x=>(closedBall_subset_ball (half_lt_self (hr x.1))).trans (hW' x.1)
      inner_cover := by
        intro x hx
        obtain ⟨j,hj⟩:=mem_iUnion.mp (hI hx)
        obtain ⟨hjI,hjV⟩:=mem_iUnion.mp hj
        refine mem_iUnion_of_mem ⟨j,hjI⟩ ?_
        have he : r j/2/2=r j/4 := by ring
        simpa only [he] using hjV }
  exact ⟨C⟩

variable {K W : Set E}

def NestedConvexCover.outer (C : NestedConvexCover K W) (i : C.index) : Set E :=
  closedBall (C.center i) (C.radius i)

def NestedConvexCover.inner (C : NestedConvexCover K W) (i : C.index) : Set E :=
  ball (C.center i) (C.radius i/2)

def NestedConvexCover.carrier (C : NestedConvexCover K W) : Set E :=
  ⋃i,closedBall (C.center i) (C.radius i/2)

def NestedConvexCover.neighborhood (C : NestedConvexCover K W) : Set E :=
  ⋃i,C.inner i

theorem NestedConvexCover.outer_neighborhood_properties [NormedSpace ℝ E] (C : NestedConvexCover K W) (i : C.index) :
    IsClosed (C.outer i) ∧ Convex ℝ (C.outer i) ∧ (interior (C.outer i)).Nonempty ∧ C.outer i⊆W :=
  ⟨isClosed_closedBall,convex_closedBall _ _,
    ⟨C.center i,ball_subset_interior_closedBall (mem_ball_self (C.radius_pos i))⟩,C.outer_inside i⟩

/-- The closed carrier has a true open inside neighborhood of K and is
covered by the interiors of the larger convex balls. -/
theorem NestedConvexCover.neighborhood_properties (C : NestedConvexCover K W) :
    IsOpen C.neighborhood ∧ K⊆C.neighborhood ∧ C.neighborhood⊆C.carrier ∧
      IsClosed C.carrier ∧ C.carrier⊆⋃i,interior (C.outer i) := by
  letI := C.finiteIndex
  refine ⟨isOpen_iUnion (fun _=>isOpen_ball),C.inner_cover,?_ ,
    isClosed_iUnion_of_finite (fun _=>isClosed_closedBall),?_⟩
  · exact iUnion_mono (fun _=>ball_subset_closedBall)
  · exact iUnion_mono (fun i=>
      (closedBall_subset_ball (half_lt_self (C.radius_pos i))).trans ball_subset_interior_closedBall)

#print axioms exists_actual_compact_nested_convex_cover
#print axioms NestedConvexCover.neighborhood_properties
end CannasHarness.Chapter07ActualCompactConvexCover

