import CannasHarness.Chapter24ActualFirstLevelLocalSlice

/-! Compact separation of actual two-point transporters, not merely
the fixed-point incidence relation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualCompactFarTransfer

variable {H X : Type}
  [One H] [TopologicalSpace H] [CompactSpace H]
  [TopologicalSpace X] [T2Space X]
  (a : H × X → X) (ha : Continuous a) (p : X)
  (V : Set H) (hV : IsOpen V) (h1 : (1 : H) ∈ V)

/-- The literal set of pairs transported by elements outside V. -/
def farPairIncidence : Set (X × X) :=
  Prod.snd '' {q : H × (X × X) | q.1 ∉ V ∧ a (q.1,q.2.1) = q.2.2}

omit [One H] in
include ha hV in
theorem farPairIncidence_isClosed : IsClosed (farPairIncidence a V) := by
  let b : H × (X × X) → X := fun q ↦ a (q.1,q.2.1)
  have hb : Continuous b := ha.comp (continuous_fst.prodMk continuous_snd.fst)
  apply isClosedMap_snd_of_compactSpace
  exact (hV.isClosed_compl.preimage continuous_fst).inter (isClosed_eq hb continuous_snd.snd)

include ha hV h1 in
/-- No element outside the prescribed identity neighborhood can
send one point near p to another point near p. Both points vary. -/
theorem exists_no_far_pair_transfer (hf : ∀ g : H, a (g,p) = p → g = 1) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ g (x y : X), x ∈ W → y ∈ W → a (g,x) = y → g ∈ V := by
  let B := farPairIncidence a V
  have hB := farPairIncidence_isClosed a ha V hV
  have hp : (p,p) ∉ B := by
    rintro ⟨⟨g,z⟩,⟨hg,haq⟩,hz⟩
    change z = (p,p) at hz
    subst z
    exact hg ((hf g haq).symm ▸ h1)
  obtain ⟨W₁,W₂,hW₁,hp₁,hW₂,hp₂,hW⟩ :=
    mem_nhds_prod_iff'.mp (hB.isOpen_compl.mem_nhds hp)
  refine ⟨W₁ ∩ W₂,hW₁.inter hW₂,⟨hp₁,hp₂⟩,?_⟩
  intro g x y hx hy hxy
  by_contra hg
  exact (hW ⟨hx.1,hy.2⟩) ⟨(g,(x,y)),⟨hg,hxy⟩,rfl⟩

#print axioms farPairIncidence_isClosed
#print axioms exists_no_far_pair_transfer
end CannasHarness.Smooth.Ch24ActualCompactFarTransfer

