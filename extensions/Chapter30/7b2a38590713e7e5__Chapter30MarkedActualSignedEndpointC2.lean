import CannasHarness.Chapter30MarkedSignedEndpointC2Upgrade

/-! Apply the exact degree-two upgrade to the original forward and
signed-reverse producer with its one common radius, and to the actual
old matching opens. No new flow, inverse, or smoothness premise is
inserted in the original signed pencil theorem. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 320000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_signed_time_one_native_C2_diffeomorph
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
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
        MarkedSignedTimeOneNativeC2 RR F Fb (markedInvariantCurveEntry RR c r) c e := by
  let c : V := (x,0)
  obtain ⟨r,W,Wb,hD,hDb,e,H⟩ :=
    exists_actual_marked_signed_time_one_native_C1_diffeomorph ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  exact ⟨r,W,Wb,hD,hDb,e,H.upgrade_to_native_C2 W Wb hBall⟩

end Cannas.ActualCoisotropicAffine
