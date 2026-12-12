import CannasHarness.Chapter27ActualCriticalClosedBandConnectedPieces
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7900000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
universe u
variable {M : Type u} [TopologicalSpace M]

/-- Restrict an actual connected closed layer to ANY smaller closed
height interval, discarding genuinely empty intersections. The remaining
pieces are still connected by the true compact quotient lemma: their
images are intersections of real intervals and their fibers are the
original connected level pieces. The smaller interval need not contain
the center of the original layer. -/
theorem actual_closed_layer_restrict [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (a b a' b' : ℝ)
    (L : ActualClosedBandLayer f a b) (hs : Icc a' b' ⊆ Icc a b) :
    Nonempty (ActualClosedBandLayer f a' b') := by
  let B := f ⁻¹' (Icc a' b')
  let Q (i : L.Index) := L.piece i∩B
  let I := {i : L.Index // (Q i).Nonempty}
  letI := L.finiteIndex
  have hB : IsClosed B := isClosed_Icc.preimage hf
  have hClosed (i : I) : IsClosed (Q i.1) := (L.closed i.1).inter hB
  have hEq (i : L.Index) (t : ℝ) (h : t∈Icc a' b') :
      Q i ∩ f ⁻¹' {t} = L.piece i∩f ⁻¹' {t} := by
    ext x
    constructor
    · rintro ⟨⟨hi,_hB⟩,hfx⟩
      exact ⟨hi,hfx⟩
    · rintro ⟨hi,hfx⟩
      have hx : f x=t := mem_singleton_iff.mp hfx
      exact ⟨⟨hi,by show f x∈Icc a' b'; rwa [hx]⟩,hfx⟩
  have hConn (i : I) : IsConnected (Q i.1) := by
    have hIm : f '' (Q i.1) = (f '' L.piece i.1) ∩ Icc a' b' := by
      ext t
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact ⟨⟨q,hq.1,rfl⟩,hq.2⟩
      · rintro ⟨⟨q,hq,rfl⟩,ht⟩
        exact ⟨q,⟨hq,ht⟩,rfl⟩
    have hC : (f '' L.piece i.1 ∩ Icc a' b').OrdConnected := (((L.connected i.1).image f hf.continuousOn).isPreconnected.ordConnected).inter ordConnected_Icc
    have hImg : IsConnected (f '' (Q i.1)) := ⟨i.2.image f,by rw [hIm]; exact hC.isPreconnected⟩
    apply actual_compact_set_connected_of_image_and_fibers (Q i.1) (hClosed i).isCompact f hf.continuousOn hImg
    intro t ht
    obtain ⟨q,hq,he⟩ := ht
    have hqt : t∈Icc a' b' := he ▸ hq.2
    have hFi := L.level i.1 t (hs hqt)
    rw [hEq i.1 t hqt]
    rcases hFi with hE | hC
    · have hN : q∈L.piece i.1 ∩ f ⁻¹' {t} := ⟨hq.1,mem_singleton_iff.mpr he⟩
      rw [hE] at hN
      exact False.elim hN
    · exact hC
  have hD : Pairwise (Disjoint on fun i : I => Q i.1) := by
    intro i j hj
    exact Disjoint.mono inter_subset_left inter_subset_left (L.disjoint (fun he => hj (Subtype.ext he)))
  have hCov : ⋃ i : I, Q i.1 = B := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.2
    · intro hx
      have hBig : x∈⋃ i, L.piece i := by rw [L.cover]; exact hs hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hBig
      have hq : x∈Q j := ⟨hj,hx⟩
      exact mem_iUnion.mpr ⟨⟨j,⟨x,hq⟩⟩,hq⟩
  refine ⟨⟨I,inferInstance,fun i => Q i.1,hClosed,hConn,hD,hCov,?_⟩⟩
  intro i t ht
  rw [hEq i.1 t ht]
  exact L.level i.1 t (hs ht)

#print axioms actual_closed_layer_restrict
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
