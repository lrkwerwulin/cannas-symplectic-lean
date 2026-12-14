import CannasHarness.Chapter30MarkedActualJointOperator

/-! A joint Fréchet derivative of the literal selected solution,
proved by an actual time-space increment split. The temporal
remainder is estimated along the perturbed initial curve on the
true interval between clocks, not assumed uniform from existence
of time partial derivatives. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

def markedSelectedClockEvaluation (F : X × ℝ → X) (z : X × ℝ) : X :=
  markedPicardLimit F z.1 z.2

def markedSelectedClockVelocity (F : X × ℝ → X) (z : X × ℝ) : X :=
  F (markedSelectedClockEvaluation F z,z.2)

def markedSelectedClockDifferential (F : X × ℝ → X) (z : X × ℝ) : X × ℝ →L[ℝ] X :=
  (markedSelectedVariationalOperator F z.1 z.2).comp (ContinuousLinearMap.fst ℝ X ℝ)+
    (ContinuousLinearMap.snd ℝ X ℝ).smulRight (markedSelectedClockVelocity F z)

omit [CompleteSpace X] in
theorem markedSelectedClockDifferential_apply (F : X × ℝ → X) (z w : X × ℝ) :
    markedSelectedClockDifferential F z w =
      markedSelectedVariationalOperator F z.1 z.2 w.1+w.2 • markedSelectedClockVelocity F z := by
  simp [markedSelectedClockDifferential]

theorem MarkedSpatialSmallWindow.selected_clock_velocity_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (markedSelectedClockVelocity F) (Box(c,r)) := by
  let E := markedSelectedClockEvaluation F
  let J : X × ℝ → X × ℝ := fun z => (E z,z.2)
  have hE : ContinuousOn E (Box(c,r)) := W.picard.limit_joint_lipschitz.continuousOn
  have hJ : ContinuousOn J (Box(c,r)) := hE.prodMk continuous_snd.continuousOn
  have hD : MapsTo J (Box(c,r)) D := by
    intro z hz
    exact W.picard.path_in_domain (W.picard.limit_path hz.1) hz.2
  exact W.fieldSmooth.continuousOn.comp hJ hD

theorem MarkedSpatialSmallWindow.selected_clock_differential_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (markedSelectedClockDifferential F) (Box(c,r)) := by
  let A := ContinuousLinearMap.fst ℝ X ℝ
  let B := ContinuousLinearMap.smulRightL ℝ (X × ℝ) X (ContinuousLinearMap.snd ℝ X ℝ)
  have hS : ContinuousOn (fun _ : X × ℝ => A) (Box(c,r)) := continuousOn_const
  have hP := W.selected_operator_continuousOn.clm_comp hS
  have hV := B.continuous.comp_continuousOn W.selected_clock_velocity_continuousOn
  exact hP.add hV

/-- At a fixed reference pair, use its actual velocity to estimate
the time increment along any sufficiently close actual curve.
This works for either clock order and on the closed endpoints. -/
theorem MarkedSpatialSmallWindow.selected_clock_time_remainder
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) {z : X × ℝ} (hz : z ∈ Box(c,r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ y ∈ Box(c,r), ‖y-z‖ < d →
      ‖markedPicardLimit F y.1 y.2-markedPicardLimit F y.1 z.2-
        (y.2-z.2) • markedSelectedClockVelocity F z‖ ≤ ε*‖y.2-z.2‖ := by
  let V := markedSelectedClockVelocity F
  have hC := W.selected_clock_velocity_continuousOn
  obtain ⟨d,hd,hV⟩ := Metric.continuousOn_iff.1 hC z hz ε hε
  refine ⟨d,hd,?_⟩
  intro y hy hNear
  let K := uIcc z.2 y.2
  let H : ℝ → X := fun u => markedPicardLimit F y.1 u-u • V z
  have hI : K ⊆ I := uIcc_subset_Icc hz.2 hy.2
  have hSol := (W.picard.limit_solves_unit hy.1).2.2
  have hDer (u : ℝ) (hu : u ∈ K) : HasDerivWithinAt H (V (y.1,u)-V z) K u := by
    have hΓ : HasDerivWithinAt (markedPicardLimit F y.1) (V (y.1,u)) I u :=
      hSol u (hI hu)
    have hLin : HasDerivWithinAt (fun a : ℝ => a • V z) (V z) K u := by
      simpa only [one_smul,id_eq] using
        ((hasDerivAt_id u).smul_const (V z)).hasDerivWithinAt (s := K)
    exact (hΓ.mono hI).sub hLin
  have hVBound (u : ℝ) (hu : u ∈ K) : ‖V (y.1,u)-V z‖ ≤ ε := by
    have hProduct : ‖(y.1,u)-z‖ ≤ ‖y-z‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      apply max_le_max le_rfl
      simp only [Prod.snd_sub,Real.norm_eq_abs]
      exact abs_sub_left_of_mem_uIcc hu
    have hClose : dist (y.1,u) z < d := by
      rw [dist_eq_norm]
      exact hProduct.trans_lt hNear
    have h := hV (y.1,u) ⟨hy.1,hI hu⟩ hClose
    rw [dist_eq_norm] at h
    exact h.le
  have hT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDer hVBound
    (convex_uIcc z.2 y.2) left_mem_uIcc right_mem_uIcc
  have hEq : H y.2-H z.2 = markedPicardLimit F y.1 y.2-markedPicardLimit F y.1 z.2-
      (y.2-z.2) • V z := by
    dsimp only [H]
    rw [sub_smul]
    abel
  rwa [hEq] at hT

theorem MarkedSpatialSmallWindow.selected_clock_hasFDerivWithinAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) {z : X × ℝ} (hz : z ∈ Box(c,r)) :
    HasFDerivWithinAt (markedSelectedClockEvaluation F) (markedSelectedClockDifferential F z)
      (Box(c,r)) z := by
  let B := Box(c,r)
  let P := markedSelectedVariationalOperator F z.1 z.2
  let V := markedSelectedClockVelocity F z
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨a,ha,hSpace⟩ := W.selected_residual_uniform hz.1 (half_pos hε)
  obtain ⟨b,hb,hTime⟩ := W.selected_clock_time_remainder hz (half_pos hε)
  have hN : Metric.ball z (min a b) ∈ 𝓝[B] z :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (lt_min ha hb))
  filter_upwards [self_mem_nhdsWithin (s := B),hN] with y hy hNear
  have hNear' : ‖y-z‖ < min a b := by simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  have h1 : ‖y.1-z.1‖ ≤ ‖y-z‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have h2 : ‖y.2-z.2‖ ≤ ‖y-z‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hA := hSpace y.1 hy.1 ((h1.trans_lt hNear').trans_le (min_le_left _ _)) z.2 hz.2
  have hB := hTime y hy (hNear'.trans_le (min_le_right _ _))
  let T := markedPicardLimit F y.1 y.2-markedPicardLimit F y.1 z.2-(y.2-z.2) • V
  let S := markedPicardLimit F y.1 z.2-markedPicardLimit F z.1 z.2-P (y.1-z.1)
  have hEq : markedSelectedClockEvaluation F y-markedSelectedClockEvaluation F z-
      markedSelectedClockDifferential F z (y-z) = T+S := by
    rw [markedSelectedClockDifferential_apply]
    change markedPicardLimit F y.1 y.2-markedPicardLimit F z.1 z.2-
      (P (y.1-z.1)+(y.2-z.2) • V) = T+S
    dsimp only [T,S]
    abel
  rw [hEq]
  calc
    _ ≤ ‖T‖+‖S‖ := norm_add_le _ _
    _ ≤ (ε/2)*‖y.2-z.2‖+(ε/2)*‖y.1-z.1‖ := add_le_add hB hA
    _ ≤ (ε/2)*‖y-z‖+(ε/2)*‖y-z‖ := add_le_add
      (mul_le_mul_of_nonneg_left h2 (half_pos hε).le)
      (mul_le_mul_of_nonneg_left h1 (half_pos hε).le)
    _ = ε*‖y-z‖ := by ring

/-- Literal native C¹ on the closed rectangular clock domain, with
its derivative there just proved by the two-variable remainder. -/
theorem MarkedSpatialSmallWindow.selected_clock_contDiffOn_one
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 1 (markedSelectedClockEvaluation F) (Box(c,r)) := by
  intro z hz
  change ContDiffWithinAt ℝ (0+1) (markedSelectedClockEvaluation F) (Box(c,r)) z
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),insert_eq_of_mem hz]
  exact ⟨_,self_mem_nhdsWithin,by simp,markedSelectedClockDifferential F,
    fun _ hy => W.selected_clock_hasFDerivWithinAt hy,
    (contDiffOn_zero.2 W.selected_clock_differential_continuousOn) z hz⟩

end Cannas.ActualCoisotropicAffine
