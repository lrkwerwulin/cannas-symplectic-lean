import CannasHarness.Chapter30MarkedActualSignedEndpointC2

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold

section OpenBundling
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Both maps of the actual native upgrade are on the same
exact opens and are literally the given open homeomorphism maps. -/
example (e : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ 2 e e.source)
    (hB : ContDiffOn ℝ 2 e.symm e.target) :
    (∀ p : markedEndpointSourceOpens e,
      ((markedEndpointNativeC2Diffeomorph e hF hB p : markedEndpointTargetOpens e) : X) = e p) ∧
    (∀ q : markedEndpointTargetOpens e,
      (((markedEndpointNativeC2Diffeomorph e hF hB).symm q : markedEndpointSourceOpens e) : X) = e.symm q) :=
  ⟨markedEndpointNativeC2Diffeomorph_forward e hF hB,markedEndpointNativeC2Diffeomorph_reverse e hF hB⟩

end OpenBundling

section SignedActual
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

/-- Invoke the actual signed producer, no given inverse or C² data.
On the exact matching opens the native forward/inverse evaluate the
two original curves, whose genuine spatial Hessians are Q and Qb. -/
example (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    let Fb := markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α)
    let Db := markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ MarkedSpatialSmallWindow Fb Db c r ∧
      Metric.closedBall c r ×ˢ K ⊆ D ∧ Metric.closedBall c r ×ˢ K ⊆ Db ∧
      ∃ e : OpenPartialHomeomorph V V,
        let S := markedInvariantCurveEntry RR c r
        e.source = S ∩ (markedPicardTimeOne F) ⁻¹' S ∧
        e.target = S ∩ (markedPicardTimeOne Fb) ⁻¹' S ∧
        (∃ φ : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) 2,
          (∀ p : markedEndpointSourceOpens e, ((φ p : markedEndpointTargetOpens e) : V) =
            markedPicardLimit F (p : V) 1) ∧
          (∀ q : markedEndpointTargetOpens e, ((φ.symm q : markedEndpointSourceOpens e) : V) =
            markedPicardLimit Fb (q : V) 1)) ∧
        (∀ p ∈ e.source, fderiv ℝ (fderiv ℝ (e : V → V)) p =
          markedSelectedSecondVariationalOperator F p 1) ∧
        (∀ q ∈ e.target, fderiv ℝ (fderiv ℝ (e.symm : V → V)) q =
          markedSelectedSecondVariationalOperator Fb q 1) := by
  dsimp only
  obtain ⟨r,W,Wb,hD,hDb,e,H⟩ :=
    exists_actual_marked_signed_time_one_native_C2_diffeomorph ρ η hρ hη h hx hFix
  have hM := H.originalEndpoint.matching
  refine ⟨r,W,Wb,hD,hDb,e,hM.source_eq,hM.target_eq,?_,?_,?_⟩
  · obtain ⟨φ,hφ,hφ'⟩ := H.nativeOpenDiffeomorph
    exact ⟨φ,fun p => (hφ p).trans (congrFun hM.forward_eq (p : V)),
      fun q => (hφ' q).trans (congrFun hM.reverse_eq (q : V))⟩
  · exact fun p hp => (H.forwardSecondDerivative p hp).fderiv
  · exact fun q hq => (H.reverseSecondDerivative q hq).fderiv

end SignedActual

#print axioms markedEndpointNativeC2Diffeomorph
#print axioms markedEndpointNativeC2Diffeomorph_forward
#print axioms markedEndpointNativeC2Diffeomorph_reverse
#print axioms MarkedSignedTimeOneNativeC1.upgrade_to_native_C2
#print axioms exists_actual_marked_signed_time_one_native_C2_diffeomorph

end Cannas.ActualCoisotropicAffine
