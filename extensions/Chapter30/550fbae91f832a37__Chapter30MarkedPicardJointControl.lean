import CannasHarness.Chapter30MarkedPicardUniqueComparison
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Actual joint continuity of the selected closed-clock curves,
by the literal 4/3 initial-value and r/4 time estimates. The
original compact-group phases commute with the selection by true
uniqueness, not by invariant cutoff or formal flow axioms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

section JointEstimate
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedPicardBallWindow.limit_joint_two_estimates
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p p' : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.closedBall c (r/2)) (hp' : p' ∈ Metric.closedBall c (r/2))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖markedPicardLimit F p t-markedPicardLimit F p' s‖ ≤
      (4/3:ℝ)*‖p-p'‖+(r/4)*‖t-s‖ := by
  calc
    _ ≤ ‖markedPicardLimit F p t-markedPicardLimit F p' t‖ +
        ‖markedPicardLimit F p' t-markedPicardLimit F p' s‖ := by
      simpa only [dist_eq_norm] using dist_triangle (markedPicardLimit F p t)
        (markedPicardLimit F p' t) (markedPicardLimit F p' s)
    _ ≤ _ := add_le_add (W.limit_initial_comparison hp hp' ht) (W.limit_time_speed hp' hs ht)

theorem MarkedPicardBallWindow.limit_joint_lipschitz
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r) :
    LipschitzOnWith (⟨4/3+r/4,by positivity [W.radiusPos]⟩ : NNReal)
      (fun z : X × ℝ => markedPicardLimit F z.1 z.2) (Metric.closedBall c (r/2) ×ˢ I) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro z hz w hw
  have hspace : ‖z.1-w.1‖ ≤ ‖z-w‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have htime : ‖z.2-w.2‖ ≤ ‖z-w‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  change dist (markedPicardLimit F z.1 z.2) (markedPicardLimit F w.1 w.2) ≤
    (4/3+r/4)*dist z w
  rw [dist_eq_norm,dist_eq_norm]
  calc
    _ ≤ (4/3:ℝ)*‖z.1-w.1‖+(r/4)*‖z.2-w.2‖ :=
      W.limit_joint_two_estimates hz.1 hw.1 hw.2 hz.2
    _ ≤ (4/3:ℝ)*‖z-w‖+(r/4)*‖z-w‖ := add_le_add
      (mul_le_mul_of_nonneg_left hspace (by norm_num))
      (mul_le_mul_of_nonneg_left htime (by positivity [W.radiusPos]))
    _ = _ := by ring

end JointEstimate

section Equivariance
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)

/-- Actual equivariance of the selected curves over one initial
invariant ball, including the closed-clock endpoints. The genuine
group translates solve the same field equation on the original
domain and uniqueness identifies them with the corresponding
selected solutions. -/
theorem actual_marked_picard_phase_equivariant
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {c p : V} {r : ℝ}
    (W : MarkedPicardBallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ markedInvariantCurveEntry RR c r) (g : G) {t : ℝ} (ht : t ∈ I) :
    markedPicardLimit (markedRelativeMoserVector B δ α) (RR g p) t =
      RR g (markedPicardLimit (markedRelativeMoserVector B δ α) p t) := by
  let F := markedRelativeMoserVector B δ α
  let γ := markedPicardLimit F p
  have hpBall : p ∈ Metric.closedBall c (r/2) :=
    Metric.ball_subset_closedBall (compactLinearInvariantCore_subset RR _ hp)
  have hpEntry : RR g p ∈ markedInvariantCurveEntry RR c r :=
    compactLinearInvariantCore_mapsTo RR _ g hp
  have hp' : RR g p ∈ Metric.ball c (r/2) :=
    compactLinearInvariantCore_subset RR _ hpEntry
  obtain ⟨hStart,hPath,hSol⟩ := W.limit_solves_unit hpBall
  have hJoint : MapsTo (fun u : ℝ => (γ u,u)) I (markedPencilLocus B δ (markedRadialCore O)) :=
    W.path_in_domain hPath
  have hSol' : markedUnitCurveSolves F (fun u => RR g (γ u)) := by
    intro u hu
    let L : V →L[ℝ] V := (RR g).toContinuousLinearMap
    have hL : HasFDerivAt L L (γ u) := L.hasFDerivAt
    have hv := hL.comp_hasDerivWithinAt u (hSol u hu)
    have hCov : F (RR g (γ u),u) = RR g (F (γ u,u)) := h.fieldCovariance g (γ u) u (hJoint hu)
    change HasDerivWithinAt (fun a => RR g (γ a)) (RR g (F (γ u,u))) I u at hv
    rwa [← hCov] at hv
  have hγ0 : RR g (γ 0) = RR g p := congrArg (RR g) hStart
  exact (W.limit_unique_actual hp' hSol' hγ0) ht

end Equivariance
end Cannas.ActualCoisotropicAffine
