import CannasHarness.Chapter30MarkedNativeEndpointDiffeomorph

/-! Bundle degree two on the same literal open subtypes and the same
existing inverse pair. The underlying topology and inverse are never
reconstructed from a new or unspecified regularity witness. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "ModelX" => 𝓘(ℝ,X)

private theorem marked_endpoint_open_codomain_C2
    {U V : Opens X} {f : U → V}
    (h : ContMDiff ModelX ModelX 2 ((Subtype.val : V → X) ∘ f)) :
    ContMDiff ModelX ModelX 2 f := by
  intro x
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp ModelX ModelX 2) f univ x
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp ModelX ModelX 2) f univ x).mp (h x)

def markedEndpointNativeC2Diffeomorph (e : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ 2 e e.source) (hG : ContDiffOn ℝ 2 e.symm e.target) :
    Diffeomorph ModelX ModelX (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 2 := by
  let U := markedEndpointSourceOpens e
  let V := markedEndpointTargetOpens e
  let hE : U ≃ V := e.toHomeomorphSourceTarget.toEquiv
  have hFC : ContMDiff ModelX ModelX 2 ((Subtype.val : V → X) ∘ hE) := by
    intro p
    have hAt : ContDiffAt ℝ 2 e (p : X) :=
      (hF p p.property).contDiffAt (e.open_source.mem_nhds p.property)
    exact (contMDiffAt_subtype_iff (U := U) (x := p)).2 hAt.contMDiffAt
  have hGC : ContMDiff ModelX ModelX 2 ((Subtype.val : U → X) ∘ hE.symm) := by
    intro q
    have hAt : ContDiffAt ℝ 2 e.symm (q : X) :=
      (hG q q.property).contDiffAt (e.open_target.mem_nhds q.property)
    exact (contMDiffAt_subtype_iff (U := V) (x := q)).2 hAt.contMDiffAt
  exact ⟨hE,marked_endpoint_open_codomain_C2 hFC,marked_endpoint_open_codomain_C2 hGC⟩

theorem markedEndpointNativeC2Diffeomorph_forward
    (e : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ 2 e e.source)
    (hG : ContDiffOn ℝ 2 e.symm e.target) (p : markedEndpointSourceOpens e) :
    ((markedEndpointNativeC2Diffeomorph e hF hG p : markedEndpointTargetOpens e) : X) = e p :=
  rfl

theorem markedEndpointNativeC2Diffeomorph_reverse
    (e : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ 2 e e.source)
    (hG : ContDiffOn ℝ 2 e.symm e.target) (q : markedEndpointTargetOpens e) :
    (((markedEndpointNativeC2Diffeomorph e hF hG).symm q : markedEndpointSourceOpens e) : X) = e.symm q :=
  rfl

end Cannas.ActualCoisotropicAffine
