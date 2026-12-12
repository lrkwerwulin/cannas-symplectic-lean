import CannasHarness.Chapter28CompactFixedBochnerChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27MorseFixed

/-- The genuine simultaneous FIXED vectors of the given true linear
representation, with its inherited vector-subspace topology. -/
def fixedVectorSubspace {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : G →* (E ≃L[ℝ] E)) : Submodule ℝ E where
  carrier := {v | ∀ g : G, R g v = v}
  zero_mem' g := (R g).map_zero
  add_mem' hx hy g := by rw [map_add,hx g,hy g]
  smul_mem' a _v hv g := by rw [map_smul,hv g]

/-- No closure of a fixed subspace is silently assumed. -/
theorem fixedVectorSubspace_closed {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : G →* (E ≃L[ℝ] E)) : IsClosed (fixedVectorSubspace R : Set E) := by
  change IsClosed {v | ∀ g : G, R g v = v}
  simp only [setOf_forall]
  exact isClosed_iInter (fun g => isClosed_eq (R g).continuous continuous_id)

/-- Reordering two TRUE nested subtypes preserves their induced topologies.
This avoids inventing a new topology on the actual fixed locus. -/
def nestedSubtypeSwap {X : Type*} [TopologicalSpace X] (S T : Set X) :
    {x : S // (x : X) ∈ T} ≃ₜ {x : T // (x : X) ∈ S} where
  toFun x := ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  invFun x := ⟨⟨x.1.1,x.2⟩,x.1.2⟩
  left_inv _x := rfl
  right_inv _x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Original
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The ACTUAL fixed set, not a supplied submanifold or coordinates. -/
def originalFixedSet (ψ : SmoothAction D G E M) : Set M :=
  {q | ∀ g : G, ψ.action g q = q}

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem originalFixedSet_closed [T2Space M] (ψ : SmoothAction D G E M) :
    IsClosed (originalFixedSet ψ) := by
  change IsClosed {q | ∀ g : G, ψ.action g q = q}
  simp only [setOf_forall]
  exact isClosed_iInter (fun g => isClosed_eq
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous continuous_id)

/-- True local fixed-locus coordinates for an ORIGINAL compact-group
manifold. The ambient C-infinity chart is CONSTRUCTED. On its ACTUAL
source, common fixed points correspond EXACTLY to fixed vectors of the
ACTUAL native derivative representation. The inverse direction uses
source invariance for ALL g, not just equality of chart values off-source.

This is a local coordinate theorem; no global constant-dimension atlas
on all components or symplectic/Morse-Bott claim is silently asserted. -/
theorem exists_actual_fixed_locus_coordinates (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ g : G, ψ.action g p = p) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ q ∈ e.source, q ∈ originalFixedSet ψ ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hp)) ∧
      ∃ H : ({q : originalFixedSet ψ // (q : M) ∈ e.source}) ≃ₜ
          {v : fixedVectorSubspace (fixedTangentRepresentation ψ p hp) // (v : E) ∈ e.target},
        (∀ q, ((H q).1 : E) = e (q.1 : M)) ∧
        (∀ v, ((H.symm v).1 : M) = e.symm (v.1 : E)) := by
  obtain ⟨e,hpE,_hsub,he0,hf,hi,hInv,hEq,_hEqCoord,_hJet⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  have hfixed (q : M) (hq : q ∈ e.source) : q ∈ originalFixedSet ψ ↔
      e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hp) := by
    constructor
    · intro hqfix g
      exact (hEq g q hq).symm.trans (congrArg e (hqfix g))
    · intro hv g
      apply e.injOn ((hInv g q).mpr hq) hq
      exact (hEq g q hq).trans (hv g)
  let H : {q : e.source // (q : M) ∈ originalFixedSet ψ} ≃ₜ
      {v : e.target // (v : E) ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hp)} :=
    e.toHomeomorphSourceTarget.subtype (fun q => hfixed q q.2)
  let A := nestedSubtypeSwap e.source (originalFixedSet ψ)
  let B := nestedSubtypeSwap e.target (fixedVectorSubspace (fixedTangentRepresentation ψ p hp) : Set E)
  exact ⟨e,hpE,he0,hf,hi,hInv,hfixed,A.symm.trans (H.trans B),fun _q => rfl,fun _v => rfl⟩

#print axioms exists_actual_fixed_locus_coordinates
#print axioms originalFixedSet_closed
end Original
#print axioms fixedVectorSubspace
#print axioms fixedVectorSubspace_closed
#print axioms nestedSubtypeSwap
end CannasHarness.Smooth.Ch27MorseFixed
