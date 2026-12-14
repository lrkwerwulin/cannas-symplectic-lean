import CannasHarness.Chapter30MarkedActualPencilIntegralEquation

/-! The genuine initialized Picard update with the accepted signed
endpoint integral on the true closed Banach ball. The full ball is
the calculation domain, not a supplied trajectory or a fixed point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 320000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X]
local notation "I" => (Icc (0 : ℝ) 1)

def MarkedPicardBallPath (c : X) (r : ℝ) (γ : ℝ → X) : Prop :=
  ContinuousOn γ I ∧ MapsTo γ I (Metric.closedBall c r)

/-- Domain and observed norm bounds for a real closed-ball
Picard construction. The desired marked relative pencil will
be shown to satisfy precisely this data on its actual locus. -/
structure MarkedPicardBallWindow (F : X × ℝ → X) (D : Set (X × ℝ)) (c : X) (r : ℝ) : Prop where
  radiusPos : 0 < r
  domain : Metric.closedBall c r ×ˢ I ⊆ D
  continuous : ContinuousOn F D
  speed : ∀ q ∈ Metric.closedBall c r, ∀ t ∈ I, ‖F (q,t)‖ ≤ r/4
  spatialLip : ∀ t ∈ I, ∀ q ∈ Metric.closedBall c r, ∀ w ∈ Metric.closedBall c r,
    ‖F (q,t)-F (w,t)‖ ≤ (1/4:ℝ)*‖q-w‖

theorem MarkedPicardBallWindow.path_in_domain
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {γ : ℝ → X} (hγ : MarkedPicardBallPath c r γ) :
    MapsTo (fun t : ℝ => (γ t,t)) I D :=
  fun _ ht => W.domain ⟨hγ.2 ht,ht⟩

variable [NormedSpace ℝ X] [CompleteSpace X]

private theorem time_integral_zero {t : ℝ} (ht : t ∈ I) :
    markedEndpointIntegral (fun _ : ℝ => (0:X)) 0 t = 0 := by
  have hd (u : ℝ) (_ : u ∈ I) :
      HasDerivWithinAt (fun _ : ℝ => (0:X)) 0 I u := (hasDerivAt_const u (0:X)).hasDerivWithinAt
  have hc : ContinuousOn (fun _ : ℝ => (0:X)) I := continuousOn_const
  have hh := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc
    (convex_Icc (0:ℝ) 1) hc hd (show (0:ℝ) ∈ I by norm_num) ht
  rwa [sub_zero] at hh

theorem MarkedPicardBallWindow.update_displacement
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {γ : ℝ → X} (hγ : MarkedPicardBallPath c r γ) (p : X) {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardUpdate F p γ t - p‖ ≤ t * (r/4) := by
  have hγGraph : ContinuousOn (fun u : ℝ => (γ u,u)) I :=
    hγ.1.prodMk continuous_id.continuousOn
  have hFγ : ContinuousOn (fun u : ℝ => F (γ u,u)) I :=
    W.continuous.comp hγGraph (W.path_in_domain hγ)
  have h0 : (0:ℝ) ∈ I := by norm_num
  have hZ : ContinuousOn (fun _ : ℝ => (0:X)) I := continuousOn_const
  have h := marked_endpoint_integral_sub_norm_le isCompact_Icc (convex_Icc 0 1)
    hFγ hZ h0 ht (C := r/4) (fun u hu => by
      let s := markedClockBetween 0 t u
      have hs : s ∈ I := markedClockBetween_mapsTo (convex_Icc 0 1) h0 ht hu
      simpa only [sub_zero] using W.speed (γ s) (hγ.2 hs) s hs)
  rw [time_integral_zero ht,sub_zero,sub_zero,abs_of_nonneg ht.1] at h
  rw [markedPicardUpdate,add_sub_cancel_left]
  exact h

theorem MarkedPicardBallWindow.update_closed_margin
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {γ : ℝ → X} (hγ : MarkedPicardBallPath c r γ) {p : X}
    (hp : p ∈ Metric.closedBall c (r/2)) {t : ℝ} (ht : t ∈ I) :
    markedPicardUpdate F p γ t ∈ Metric.closedBall c (3*r/4) := by
  have hp' : ‖p-c‖ ≤ r/2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hp
  have hu := W.update_displacement hγ p ht
  have htime : t*(r/4) ≤ r/4 := mul_le_of_le_one_left (by positivity [W.radiusPos]) ht.2
  rw [Metric.mem_closedBall,dist_eq_norm]
  calc
    _ ≤ ‖markedPicardUpdate F p γ t-p‖ + ‖p-c‖ := by
      simpa only [dist_eq_norm] using dist_triangle (markedPicardUpdate F p γ t) p c
    _ ≤ r/4 + r/2 := add_le_add (hu.trans htime) hp'
    _ = 3*r/4 := by ring

theorem MarkedPicardBallWindow.update_self_map
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {γ : ℝ → X} (hγ : MarkedPicardBallPath c r γ) {p : X}
    (hp : p ∈ Metric.closedBall c (r/2)) :
    MarkedPicardBallPath c r (markedPicardUpdate F p γ) := by
  refine ⟨fun t ht => ?_,fun t ht => ?_⟩
  · exact (marked_picard_update_hasDerivWithinAt W.continuous hγ.1 (W.path_in_domain hγ)
      p ht).continuousWithinAt
  · exact Metric.closedBall_subset_closedBall (by linarith only [W.radiusPos])
      (W.update_closed_margin hγ hp ht)

theorem MarkedPicardBallWindow.update_quarter_bound
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {γ ζ : ℝ → X} (hγ : MarkedPicardBallPath c r γ) (hζ : MarkedPicardBallPath c r ζ)
    {C : ℝ} (hC : 0 ≤ C) (hGraph : ∀ u ∈ I, ‖γ u-ζ u‖ ≤ C) (p : X)
    {t : ℝ} (ht : t ∈ I) :
    ‖markedPicardUpdate F p γ t-markedPicardUpdate F p ζ t‖ ≤ (1/4:ℝ)*C := by
  have hDiff (u : ℝ) (hu : u ∈ I) : ‖F (γ u,u)-F (ζ u,u)‖ ≤ (1/4:ℝ)*C :=
    (W.spatialLip u hu (γ u) (hγ.2 hu) (ζ u) (hζ.2 hu)).trans
      (mul_le_mul_of_nonneg_left (hGraph u hu) (by norm_num))
  exact (marked_picard_update_difference_bound W.continuous hγ.1 hζ.1 (W.path_in_domain hγ)
    (W.path_in_domain hζ) hDiff p ht).trans
      (mul_le_of_le_one_left (mul_nonneg (by norm_num) hC) ht.2)

end Cannas.ActualCoisotropicAffine
