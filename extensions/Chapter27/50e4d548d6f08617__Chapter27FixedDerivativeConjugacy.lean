import CannasHarness.Chapter27ActualEquivariantMomentCoordinates
import Mathlib.Topology.LocallyConstant.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedConjugacy
open Ch27MorseFixed Ch27ActualMomentCoordinates
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart

/-- Genuine restriction of an actual continuous linear conjugacy to the
simultaneous fixed subspaces. Both directions retain the inherited topology. -/
def fixedEquivOfIntertwining {G E : Type*} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : G →* (E ≃L[ℝ] E)) (L : E ≃L[ℝ] E)
    (h : ∀ g v, L (A g v) = B g (L v)) :
    fixedVectorSubspace A ≃L[ℝ] fixedVectorSubspace B where
  toFun v := ⟨L v,fun g => (h g v).symm.trans (congrArg L (v.2 g))⟩
  invFun v := ⟨L.symm v,fun g => by
    apply L.injective
    rw [h,L.apply_symm_apply,v.2 g]⟩
  left_inv v := Subtype.ext (L.symm_apply_apply v)
  right_inv v := Subtype.ext (L.apply_symm_apply v)
  map_add' u v := Subtype.ext (L.map_add u v)
  map_smul' a v := Subtype.ext (L.map_smul a v)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Differentiate ACTUAL chart equivariance at ANY actual fixed q in its
source. The conjugating derivative is the genuine native derivative of e,
not a supplied linear isomorphism. -/
theorem actual_fixed_derivative_intertwines (ψ : SmoothAction D G E M)
    (R : G →* (E ≃L[ℝ] E)) (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hEq : ∀ g q, q ∈ e.source → e (ψ.action g q) = R g (e q))
    (q : M) (hq : q ∈ e.source) (hqf : ∀ g, ψ.action g q = q)
    (g : G) (v : E) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q)
      (fixedTangentRepresentation ψ q hqf g v) =
      R g ((show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q) v) := by
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  have heq := ((he q hq).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hact : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have heact : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (ψ.action g q) := by
    simpa only [hqf g] using heq
  have hleft := mfderiv_comp q heact (hact.mdifferentiableAt (by simp))
  have hpoint : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (ψ.action g q)) = B :=
    congrArg (fun z : M => (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e z)) (hqf g)
  have hleft' : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e ∘ ψ.action g) q) =
      B.comp (fixedTangentRepresentation ψ q hqf g).toContinuousLinearMap :=
    hleft.trans (congrArg (fun C : E →L[ℝ] E => C.comp
      (fixedTangentRepresentation ψ q hqf g).toContinuousLinearMap) hpoint)
  have hRg := (R g).toContinuousLinearMap.hasFDerivAt (x := e q)
  have hright := mfderiv_comp q hRg.hasMFDerivAt.mdifferentiableAt heq
  have hright' : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (R g ∘ e) q) =
      (R g).toContinuousLinearMap.comp B := by
    exact hright.trans (congrArg (fun C : E →L[ℝ] E => C.comp B) hRg.hasMFDerivAt.mfderiv)
  have hloc : (e ∘ ψ.action g) =ᶠ[𝓝 q] (R g ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hq] with z hz
    exact hEq g z hz
  have hd := hloc.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  exact (congrArg (fun C : E →L[ℝ] E => C v) hleft').symm.trans
    ((congrArg (fun C : E →L[ℝ] E => C v) hd).trans
      (congrArg (fun C : E →L[ℝ] E => C v) hright'))

variable [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]

/-- Actual fixed tangent dimension, defined from the ORIGINAL action and
its native derivative at the actual fixed point. -/
def actualFixedDimension (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) : ℕ :=
  Module.finrank ℝ (fixedVectorSubspace (fixedTangentRepresentation ψ p p.2))

/-- No local constant-rank hypothesis: actual Bochner charts and native
chain rules construct the fixed-tangent conjugacies at every nearby
fixed point. Thus actual dimension is locally constant. -/
theorem actualFixedDimension_locallyConstant (ψ : SmoothAction D G E M) :
    IsLocallyConstant (actualFixedDimension ψ) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨e,hp,_hsub,_hzero,he,hi,_hInv,hEq,_hCoord,_hJet⟩ :=
    exists_original_smooth_equivariant_chart ψ p p.2
  refine ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val,hp,?_⟩
  intro q hq
  let L : E ≃L[ℝ] E := (nativePartialChart_mDifferentiable e he hi).mfderiv hq
  let T := fixedEquivOfIntertwining (fixedTangentRepresentation ψ q q.2)
    (fixedTangentRepresentation ψ p p.2) L
    (actual_fixed_derivative_intertwines ψ _ e he hEq q hq q.2)
  exact T.toLinearEquiv.finrank_eq

/-- Actual fixed tangent dimension is constant on each genuine connected
component of the original inherited-topology fixed set. -/
theorem actualFixedDimension_on_component (ψ : SmoothAction D G E M)
    (p q : originalFixedSet ψ) (hq : q ∈ connectedComponent p) :
    actualFixedDimension ψ q = actualFixedDimension ψ p :=
  (actualFixedDimension_locallyConstant ψ).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hq mem_connectedComponent
end Original
#print axioms fixedEquivOfIntertwining
#print axioms actual_fixed_derivative_intertwines
#print axioms actualFixedDimension_locallyConstant
#print axioms actualFixedDimension_on_component
end CannasHarness.Smooth.Ch27FixedConjugacy
