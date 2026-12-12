import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit

variable {T M V : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [TopologicalSpace M] [T2Space M]

/-- A genuine compact orbit that is the entire moment fiber locally
in an open neighborhood of that orbit is the whole fiber, as soon as
the latter is connected. No global orbit-fiber equality is input.
This uses the original topology on both the orbit and the level. -/
theorem connectedMomentFiber_eq_actualOpenOrbit
    (μ : M→V) (q : V) (orb : T→M) (hOrb : Continuous orb)
    (hInv : ∀ t,μ (orb t)=q) (hConn : IsPreconnected (μ ⁻¹' ({q}:Set V)))
    (W : Set M) (hW : IsOpen W) (hContains : range orb⊆W)
    (hLoc : ∀ x∈W,μ x=q→x∈range orb) :
    μ ⁻¹' ({q}:Set V)=range orb := by
  let F := μ ⁻¹' ({q}:Set V)
  let S : Set F := Subtype.val ⁻¹' range orb
  letI : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hConn
  have hClosed : IsClosed S :=
    (isCompact_range hOrb).isClosed.preimage continuous_subtype_val
  have hEq : S=Subtype.val ⁻¹' W := by
    ext x
    change x.val∈range orb ↔ x.val∈W
    exact ⟨fun hx↦hContains hx,fun hx↦hLoc x.val hx (mem_singleton_iff.mp x.property)⟩
  have hOpen : IsOpen S := hEq.symm ▸ hW.preimage continuous_subtype_val
  have hNe : S.Nonempty := by
    obtain ⟨t⟩ := ‹Nonempty T›
    exact ⟨⟨orb t,mem_singleton_iff.mpr (hInv t)⟩,mem_range_self t⟩
  have hAll : S=univ := (isClopen_iff.mp ⟨hClosed,hOpen⟩).resolve_left hNe.ne_empty
  ext x
  refine ⟨fun hx↦?_,?_⟩
  · have hxF : (⟨x,hx⟩ : F)∈S := hAll.symm ▸ mem_univ _
    exact hxF
  · rintro ⟨t,rfl⟩
    exact mem_singleton_iff.mpr (hInv t)

end CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
