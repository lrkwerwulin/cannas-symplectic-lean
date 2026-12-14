import CannasHarness.Chapter30MarkedReflectedSmallSpatialWindow
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Restriction at the actual terminal clock and the genuine native
C¹ diffeomorphism on the two exact open matching domains. The
backwards field is not an abstract inverse map. Conversely, no
global inverse or smoothness beyond degree one is asserted. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 470000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function TopologicalSpace
open scoped ContDiff Manifold Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "ModelX" => 𝓘(ℝ,X)
local notation "Clock" => (Icc (0 : ℝ) 1)

theorem MarkedSelectedJointC1.time_one_contDiffOn [CompleteSpace X]
    {F : X × ℝ → X} {S : Set X} (H : MarkedSelectedJointC1 F S) :
    ContDiffOn ℝ 1 (markedPicardTimeOne F) S := by
  let j : X → X × ℝ := fun p => (p,1)
  have hJ : ContDiff ℝ 1 j := contDiff_id.prodMk contDiff_const
  have hTo : MapsTo j S (S ×ˢ Clock) := fun _ hp => ⟨hp,by norm_num⟩
  exact H.closedClockC1.comp hJ.contDiffOn hTo

def markedEndpointSourceOpens (e : OpenPartialHomeomorph X X) : Opens X :=
  ⟨e.source,e.open_source⟩

def markedEndpointTargetOpens (e : OpenPartialHomeomorph X X) : Opens X :=
  ⟨e.target,e.open_target⟩

private theorem marked_endpoint_open_codomain_C1
    {U V : Opens X} {f : U → V}
    (h : ContMDiff ModelX ModelX 1 ((Subtype.val : V → X) ∘ f)) :
    ContMDiff ModelX ModelX 1 f := by
  intro x
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp ModelX ModelX 1) f univ x
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp ModelX ModelX 1) f univ x).mp (h x)

/-- The existing genuine inverse pair defines a native rank-one
diffeomorphism between the same literal open subtypes, with both
manifold differentiability proofs at precisely degree one. -/
def markedEndpointNativeC1Diffeomorph (e : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ 1 e e.source) (hG : ContDiffOn ℝ 1 e.symm e.target) :
    Diffeomorph ModelX ModelX (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 1 := by
  let U := markedEndpointSourceOpens e
  let V := markedEndpointTargetOpens e
  let hE : U ≃ V := e.toHomeomorphSourceTarget.toEquiv
  have hFC : ContMDiff ModelX ModelX 1 ((Subtype.val : V → X) ∘ hE) := by
    intro p
    have hAt : ContDiffAt ℝ 1 e (p : X) :=
      (hF p p.property).contDiffAt (e.open_source.mem_nhds p.property)
    exact (contMDiffAt_subtype_iff (U := U) (x := p)).2 hAt.contMDiffAt
  have hGC : ContMDiff ModelX ModelX 1 ((Subtype.val : U → X) ∘ hE.symm) := by
    intro q
    have hAt : ContDiffAt ℝ 1 e.symm (q : X) :=
      (hG q q.property).contDiffAt (e.open_target.mem_nhds q.property)
    exact (contMDiffAt_subtype_iff (U := V) (x := q)).2 hAt.contMDiffAt
  exact ⟨hE,marked_endpoint_open_codomain_C1 hFC,marked_endpoint_open_codomain_C1 hGC⟩

theorem markedEndpointNativeC1Diffeomorph_forward
    (e : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ 1 e e.source)
    (hG : ContDiffOn ℝ 1 e.symm e.target) (p : markedEndpointSourceOpens e) :
    ((markedEndpointNativeC1Diffeomorph e hF hG p : markedEndpointTargetOpens e) : X) = e p :=
  rfl

theorem markedEndpointNativeC1Diffeomorph_reverse
    (e : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ 1 e e.source)
    (hG : ContDiffOn ℝ 1 e.symm e.target) (q : markedEndpointTargetOpens e) :
    (((markedEndpointNativeC1Diffeomorph e hF hG).symm q : markedEndpointSourceOpens e) : X) = e.symm q :=
  rfl

/-- Exact inverse derivative identities at paired points of an
actual open partial homeomorphism. In this use both derivatives
come from the proven genuine forward and backward selected curves. -/
theorem marked_endpoint_inverse_derivative_at (e : OpenPartialHomeomorph X X)
    {p : X} (hp : p ∈ e.source) {L K : X →L[ℝ] X}
    (hL : HasFDerivAt e L p) (hK : HasFDerivAt e.symm K (e p)) :
    K.comp L = ContinuousLinearMap.id ℝ X ∧ L.comp K = ContinuousLinearMap.id ℝ X := by
  have hLId : ∀ᶠ q in 𝓝 p, e.symm (e q) = q :=
    by
      filter_upwards [e.open_source.mem_nhds hp] with q hq
      exact e.left_inv hq
  have hKId : ∀ᶠ q in 𝓝 (e p), e (e.symm q) = q :=
    by
      filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with q hq
      exact e.right_inv hq
  have hLAt : HasFDerivAt e L (e.symm (e p)) := by rwa [e.left_inv hp]
  exact ⟨(hK.comp p hL).unique ((hasFDerivAt_id p).congr_of_eventuallyEq hLId),
    (hLAt.comp (e p) hK).unique ((hasFDerivAt_id (e p)).congr_of_eventuallyEq hKId)⟩

end Cannas.ActualCoisotropicAffine
