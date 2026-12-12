import CannasHarness.Chapter27HaarFixedSymplecticTangent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HaarNormal
open Ch27MorseFixed Ch27HaarFixedTangent
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The ACTUAL kernel of the original normalized Haar projection, with
its inherited subspace topology/norm, not a supplied complement. -/
def actualHaarNormal (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) : Submodule ℝ E :=
  (haarFixedProjectionCLM R hR).ker

/-- The genuine nonfixed part v - P v belongs to the actual Haar kernel. -/
def actualNormalPart (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) : E →L[ℝ] actualHaarNormal R hR :=
  (ContinuousLinearMap.id ℝ E -
    (fixedVectorSubspace R).subtypeL.comp (haarFixedProjectionCLM R hR)).codRestrict
      (actualHaarNormal R hR) (fun v => by
        change haarFixedProjectionCLM R hR (v - (haarFixedProjectionCLM R hR v : E)) = 0
        rw [map_sub,haarFixedProjectionCLM_fixed,sub_self])

theorem actualNormalPart_val (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (v : E) :
    (actualNormalPart R hR v : E) = v - (haarFixedProjectionCLM R hR v : E) := rfl

/-- Constructed genuine splitting of the ORIGINAL normed tangent space.
Both summands retain their original induced norms/topologies. -/
def actualHaarSplitting (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) :
    E ≃L[ℝ] fixedVectorSubspace R × actualHaarNormal R hR :=
  (show E ≃ₗ[ℝ] fixedVectorSubspace R × actualHaarNormal R hR from {
    toFun := fun v => (haarFixedProjectionCLM R hR v,actualNormalPart R hR v)
    invFun := fun q => (q.1 : E) + (q.2 : E)
    left_inv := fun v => by
      change (haarFixedProjectionCLM R hR v : E) +
        (v - (haarFixedProjectionCLM R hR v : E)) = v
      abel
    right_inv := fun q => by
      have hn : haarFixedProjectionCLM R hR (q.2 : E) = 0 := q.2.2
      apply Prod.ext
      · change haarFixedProjectionCLM R hR ((q.1 : E) + (q.2 : E)) = q.1
        rw [map_add,haarFixedProjectionCLM_fixed,hn,add_zero]
      · apply Subtype.ext
        change (q.1 : E) + (q.2 : E) -
          (haarFixedProjectionCLM R hR ((q.1 : E) + (q.2 : E)) : E) = q.2
        rw [map_add,haarFixedProjectionCLM_fixed,hn,add_zero]
        abel
    map_add' := fun u v => Prod.ext (map_add _ u v) (map_add _ u v)
    map_smul' := fun a v => Prod.ext (map_smul _ a v) (map_smul _ a v) }).toContinuousLinearEquiv

theorem actualHaarSplitting_apply (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (v : E) :
    actualHaarSplitting R hR v = (haarFixedProjectionCLM R hR v,actualNormalPart R hR v) := rfl

theorem actualHaarSplitting_symm_apply (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (q : fixedVectorSubspace R × actualHaarNormal R hR) :
    (actualHaarSplitting R hR).symm q = (q.1 : E) + (q.2 : E) := rfl

/-- Actual normal splitting detects the original fixed subspace exactly. -/
theorem actualNormalPart_eq_zero_iff (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (v : E) :
    actualNormalPart R hR v = 0 ↔ v ∈ fixedVectorSubspace R := by
  constructor
  · intro h
    have hv : v = (haarFixedProjectionCLM R hR v : E) :=
      sub_eq_zero.mp (congrArg (fun n : actualHaarNormal R hR => (n : E)) h)
    exact hv ▸ (haarFixedProjectionCLM R hR v).2
  · intro h
    apply Subtype.ext
    change v - (haarFixedProjectionCLM R hR v : E) = 0
    exact sub_eq_zero.mpr (haarFixedProjection_of_fixed R v h).symm

#print axioms actualHaarNormal
#print axioms actualNormalPart
#print axioms actualNormalPart_val
#print axioms actualHaarSplitting
#print axioms actualHaarSplitting_apply
#print axioms actualHaarSplitting_symm_apply
#print axioms actualNormalPart_eq_zero_iff
end CannasHarness.Smooth.Ch27HaarNormal
