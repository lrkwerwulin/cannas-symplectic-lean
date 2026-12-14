import CannasHarness.Chapter28ActualPhysicalRadialCover

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology
namespace CannasHarness.Chapter28ActualCompactCorePairLebesgue
open CannasHarness.Chapter28ActualPhysicalRadialCover

variable {ι V : Type} [NormedAddCommGroup V]
variable {P : Set V} {U : ι → Set V}

/-- The actual attained compact core of a coarse ball. Its
radius is larger than the covering radius but smaller than the
ambient original parent margin. -/
def actualPhysicalCompactCore (B : ActualPhysicalLebesgueBallCover P U) (i : ↥B.centers) : Set V :=
  P ∩ closedBall (i.val.val : V) (2*B.radius)

def actualPhysicalCompactPairCore (B : ActualPhysicalLebesgueBallCover P U) (i j : ↥B.centers) : Set V :=
  actualPhysicalCompactCore B i ∩ actualPhysicalCompactCore B j

theorem actualPhysicalCompactPairCore_isCompact (B : ActualPhysicalLebesgueBallCover P U)
    (hP : IsCompact P) (i j : ↥B.centers) :
    IsCompact (actualPhysicalCompactPairCore B i j) :=
  (hP.inter_right isClosed_closedBall).inter (hP.inter_right isClosed_closedBall)

theorem exists_actualPhysicalCompactCoreParents (B : ActualPhysicalLebesgueBallCover P U) :
    ∃ parent : ↥B.centers → ι, ∀ i : ↥B.centers,
      ball (i.val.val : V) (4*B.radius) ⊆ U (parent i) := by
  classical
  have h (i : ↥B.centers) := B.parent_room i.val.val i.val.property
  choose parent hParent using h
  exact ⟨parent,hParent⟩

theorem actualPhysicalCompactCore_subset_parent (B : ActualPhysicalLebesgueBallCover P U)
    (parent : ↥B.centers → ι) (hParent : ∀ i : ↥B.centers,
      ball (i.val.val : V) (4*B.radius) ⊆ U (parent i)) (i : ↥B.centers) :
    actualPhysicalCompactCore B i ⊆ P ∩ U (parent i) := by
  intro x hx
  exact ⟨hx.1,hParent i (mem_ball.mpr ((mem_closedBall.mp hx.2).trans_lt (by linarith only [B.pos])))⟩

/-- The chosen local germs may have entirely different domains
on each attained coarse pair. Compactness first gives a radius
for each true core pair, then finite minima give one uniform
positive radius. This also works if some true core pairs are empty. -/
theorem exists_actualPhysicalCompactCorePairLebesgue
    (B : ActualPhysicalLebesgueBallCover P U) (hP : IsCompact P)
    (W : ∀ i j : ↥B.centers, ↥(actualPhysicalCompactPairCore B i j) → Set V)
    (ho : ∀ i j q, IsOpen (W i j q)) (hq : ∀ i j q, q.val ∈ W i j q) :
    ∃ ε > 0, ∀ i j, ∀ x ∈ actualPhysicalCompactPairCore B i j,
      ∃ q : ↥(actualPhysicalCompactPairCore B i j), ball x ε ⊆ W i j q := by
  classical
  have h (i j : ↥B.centers) :
      ∃ ε > 0, ∀ x ∈ actualPhysicalCompactPairCore B i j,
        ∃ q : ↥(actualPhysicalCompactPairCore B i j), ball x ε ⊆ W i j q :=
    lebesgue_number_lemma_of_metric (actualPhysicalCompactPairCore_isCompact B hP i j)
      (ho i j) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hq i j ⟨x,hx⟩⟩)
  choose r hr hRoom using h
  let Z : Finset ℝ := insert 1 ((Finset.univ : Finset (↥B.centers × ↥B.centers)).image
    (fun p ↦ r p.1 p.2))
  have hn : Z.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := Z.min' hn
  have he : 0 < ε := by
    have hε : ε ∈ Z := Finset.min'_mem Z hn
    rcases Finset.mem_insert.mp hε with h₁ | hOther
    · rw [h₁]; exact zero_lt_one
    · obtain ⟨p,_,he⟩ := Finset.mem_image.mp hOther
      rw [←he]; exact hr p.1 p.2
  have heR (i j : ↥B.centers) : ε ≤ r i j :=
    Finset.min'_le Z _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
      (fun p : ↥B.centers × ↥B.centers ↦ r p.1 p.2) (Finset.mem_univ (i,j))))
  refine ⟨ε,he,?_⟩
  intro i j x hx
  obtain ⟨q,hq⟩ := hRoom i j x hx
  exact ⟨q,(ball_subset_ball (heR i j)).trans hq⟩

#print axioms actualPhysicalCompactPairCore_isCompact
#print axioms exists_actualPhysicalCompactCoreParents
#print axioms actualPhysicalCompactCore_subset_parent
#print axioms exists_actualPhysicalCompactCorePairLebesgue
end CannasHarness.Chapter28ActualCompactCorePairLebesgue
