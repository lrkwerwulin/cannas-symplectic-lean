import CannasHarness.Chapter30MarkedActualOffmarkPicard

/-! Use actual native velocity bounds on the same closed Picard
ball to compare canonical selected trajectories, and trap any
other actual trajectory from the open half ball before comparing.
No supplied staying or uniqueness hypothesis enters. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedPicardBallWindow.limit_time_speed
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.closedBall c (r/2)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖markedPicardLimit F p t-markedPicardLimit F p s‖ ≤ (r/4)*‖t-s‖ := by
  let γ := markedPicardLimit F p
  obtain ⟨_,hP,hSol⟩ := W.limit_solves_unit hp
  have hV (u : ℝ) (hu : u ∈ I) : ‖F (γ u,u)‖ ≤ r/4 :=
    W.speed (γ u) (hP.2 hu) u hu
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hSol hV (convex_Icc 0 1) hs ht

theorem MarkedPicardBallWindow.limit_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p p' : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.closedBall c (r/2)) (hp' : p' ∈ Metric.closedBall c (r/2))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖markedPicardLimit F p t-markedPicardLimit F p' t‖ ≤
      (4/3:ℝ)*‖markedPicardLimit F p s-markedPicardLimit F p' s‖ := by
  let γ := markedPicardLimit F p
  let ζ := markedPicardLimit F p'
  obtain ⟨_,hP,hSol⟩ := W.limit_solves_unit hp
  obtain ⟨_,hQ,hSol'⟩ := W.limit_solves_unit hp'
  have hV (u : ℝ) (hu : u ∈ I) :
      ‖F (γ u,u)-F (ζ u,u)‖ ≤ (1/4:ℝ)*‖γ u-ζ u‖ :=
    W.spatialLip u hu (γ u) (hP.2 hu) (ζ u) (hQ.2 hu)
  have hD (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt γ (F (γ u,u)) I u := hSol u hu
  have hD' (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt ζ (F (ζ u,u)) I u := hSol' u hu
  exact marked_unit_curve_two_time_comparison hD hD' hV s hs t ht

theorem MarkedPicardBallWindow.limit_initial_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p p' : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.closedBall c (r/2)) (hp' : p' ∈ Metric.closedBall c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardLimit F p t-markedPicardLimit F p' t‖ ≤ (4/3:ℝ)*‖p-p'‖ := by
  have H := W.limit_comparison hp hp' (show (0:ℝ) ∈ I by norm_num) ht
  rw [(W.limit_solves_unit hp).1,(W.limit_solves_unit hp').1] at H
  exact H

omit [CompleteSpace X] in
theorem MarkedPicardBallWindow.actual_candidate_stays
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    {ζ : ℝ → X} (hSol : markedUnitCurveSolves F ζ)
    (hStart : ζ 0 ∈ Metric.ball c (r/2)) :
    MapsTo ζ I (Metric.closedBall c r) := by
  have hStart' : ‖ζ 0-c‖ < r/2 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hStart
  have hSpeed (t : ℝ) (ht : t ∈ I) (hBall : ζ t ∈ Metric.closedBall c r) :
      ‖F (ζ t,t)‖ ≤ r/4 := W.speed (ζ t) hBall t ht
  intro t ht
  have hD (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt ζ (F (ζ u,u)) I u := hSol u hu
  have hv := marked_first_hit_closedBall_barrier W.radiusPos hD hStart' hSpeed t ht
  rw [Metric.mem_closedBall,dist_eq_norm]
  linarith only [hv,W.radiusPos]

/-- The literal Picard limit is the unique actual closed-clock curve
from this starting point, even when competing curves are not assumed
to stay in the ball. The clock outside the unit interval is irrelevant. -/
theorem MarkedPicardBallWindow.limit_unique_actual
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.ball c (r/2)) {ζ : ℝ → X} (hSol : markedUnitCurveSolves F ζ)
    (hStart : ζ 0 = p) :
    EqOn (markedPicardLimit F p) ζ I := by
  let γ := markedPicardLimit F p
  obtain ⟨hγ0,hP,hSol'⟩ := W.limit_solves_unit (Metric.ball_subset_closedBall hp)
  have hB : MapsTo ζ I (Metric.closedBall c r) :=
    W.actual_candidate_stays hSol (hStart.symm ▸ hp)
  have hV (u : ℝ) (hu : u ∈ I) :
      ‖F (γ u,u)-F (ζ u,u)‖ ≤ (1/4:ℝ)*‖γ u-ζ u‖ :=
    W.spatialLip u hu (γ u) (hP.2 hu) (ζ u) (hB hu)
  have hD (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt γ (F (γ u,u)) I u := hSol' u hu
  have hD' (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt ζ (F (ζ u,u)) I u := hSol u hu
  intro t ht
  have h := marked_unit_curve_two_time_comparison hD hD' hV 0 (by norm_num) t ht
  change ‖markedPicardLimit F p t-ζ t‖ ≤ (4/3:ℝ)*‖markedPicardLimit F p 0-ζ 0‖ at h
  rw [hγ0,hStart,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end Cannas.ActualCoisotropicAffine
