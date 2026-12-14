import CannasHarness.Chapter30MarkedActualJointC1

/-! A real Banach-space inhomogeneous linear Picard construction, for
the operator space of the second spatial variation. The large proof
ball is chosen from the compact clock's true forcing bound; the chosen
curve is the literal finite-mesh Picard limit, independent of that
proof ball. An attained-max estimate is also available for a residual. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndY" => (Y →L[ℝ] Y)

/-- Uniform absorption on the same real closed clock, with arbitrary
continuous forcing as bounded in the displayed ODE. -/
theorem marked_small_applied_forced_residual_bound
    {L : ℝ → Y → Y} {H Z : ℝ → Y} {C : ℝ}
    (h0 : Z 0 = 0)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (L t (Z t) + H t) I t)
    (hL : ∀ t ∈ I, ∀ v : Y, ‖L t v‖ ≤ (1/8:ℝ)*‖v‖) (hC : 0 ≤ C)
    (hH : ∀ t ∈ I, ‖H t‖ ≤ C) :
    ∀ t ∈ I, ‖Z t‖ ≤ (8/7:ℝ)*C := by
  have hCont : ContinuousOn Z I := fun t ht => (hZ t ht).continuousWithinAt
  have hNorm : ContinuousOn (fun t => ‖Z t‖) I := continuous_norm.comp_continuousOn hCont
  have ht0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,ht0⟩ hNorm
  let M := ‖Z u‖
  have hM (t : ℝ) (ht : t ∈ I) : ‖Z t‖ ≤ M := (isMaxOn_iff.mp hMax) t ht
  let S := (1/8:ℝ)*M + C
  have hV (t : ℝ) (ht : t ∈ I) : ‖L t (Z t) + H t‖ ≤ S := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (hH t ht))
    exact (hL t ht _).trans (mul_le_mul_of_nonneg_left (hM t ht) (by norm_num))
  have hMean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hZ hV (convex_Icc 0 1) ht0 hu
  rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hu.1] at hMean
  have hS : 0 ≤ S := by dsimp only [S,M]; positivity
  have hAbsorb : M ≤ S := hMean.trans (mul_le_of_le_one_right hS hu.2)
  have hFin : M ≤ (8/7:ℝ)*C := by
    dsimp only [S] at hAbsorb
    linarith only [hAbsorb]
  exact fun t ht => (hM t ht).trans hFin

theorem marked_small_forced_residual_bound
    {L : ℝ → EndY} {H Z : ℝ → Y} {C : ℝ}
    (h0 : Z 0 = 0)
    (hZ : ∀ t ∈ I, HasDerivWithinAt Z (L t (Z t) + H t) I t)
    (hL : ∀ t ∈ I, ‖L t‖ ≤ (1/8:ℝ)) (hC : 0 ≤ C)
    (hH : ∀ t ∈ I, ‖H t‖ ≤ C) :
    ∀ t ∈ I, ‖Z t‖ ≤ (8/7:ℝ)*C :=
  marked_small_applied_forced_residual_bound (L := fun t v => L t v) h0 hZ
    (fun t ht v => ((L t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg v))) hC hH

def markedForcedVariationalField (L : ℝ → Y → Y) (H : ℝ → Y) (z : Y × ℝ) : Y :=
  L z.2 z.1 + H z.2

def markedForcedVariationalOperator (L : ℝ → Y → Y) (H : ℝ → Y) (t : ℝ) : Y :=
  markedPicardLimit (markedForcedVariationalField L H) 0 t

structure MarkedNativeForcedVariationalCurve (L : ℝ → Y → Y) (H : ℝ → Y) : Prop where
  initial : markedForcedVariationalOperator L H 0 = 0
  ode : ∀ t ∈ I, HasDerivWithinAt (markedForcedVariationalOperator L H)
    (L t (markedForcedVariationalOperator L H t) + H t) I t

omit [NormedSpace ℝ Y] in
theorem marked_forced_variational_window {L : ℝ → Y → Y} {H : ℝ → Y} {C : ℝ}
    (hL : ContinuousOn (fun z : Y × ℝ => L z.2 z.1) ((univ : Set Y) ×ˢ I))
    (hH : ContinuousOn H I) (hC : 0 ≤ C)
    (hZero : ∀ t ∈ I, L t 0 = 0)
    (hSmall : ∀ t ∈ I, ∀ v w : Y, ‖L t v-L t w‖ ≤ (1/8:ℝ)*‖v-w‖)
    (hBound : ∀ t ∈ I, ‖H t‖ ≤ C) :
    MarkedPicardBallWindow (markedForcedVariationalField L H)
      ((univ : Set Y) ×ˢ I) 0 (8*(C+1)) := by
  let T := (univ : Set Y) ×ˢ I
  let r := 8*(C+1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hπ : MapsTo (Prod.snd : Y × ℝ → ℝ) T I := fun _ h => h.2
  have hHC : ContinuousOn (fun z : Y × ℝ => H z.2) T :=
    hH.comp continuous_snd.continuousOn hπ
  have hField : ContinuousOn (markedForcedVariationalField L H) T :=
    hL.add hHC
  have hAt (t : ℝ) (ht : t ∈ I) (v : Y) : ‖L t v‖ ≤ (1/8:ℝ)*‖v‖ := by
    simpa only [hZero t ht,sub_zero] using hSmall t ht v 0
  refine ⟨hr,Set.prod_mono (subset_univ _) Subset.rfl,hField,?_,?_⟩
  · intro z hz t ht
    have hz' : ‖z‖ ≤ r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz
    change ‖L t z + H t‖ ≤ r/4
    calc
      _ ≤ ‖L t z‖ + ‖H t‖ := norm_add_le _ _
      _ ≤ (1/8:ℝ)*r + C := add_le_add
        ((hAt t ht z).trans (mul_le_mul_of_nonneg_left hz' (by norm_num))) (hBound t ht)
      _ ≤ r/4 := by dsimp only [r]; linarith only [hC]
  · intro t ht z _ w _
    change ‖L t z + H t - (L t w + H t)‖ ≤ (1/4:ℝ)*‖z-w‖
    rw [add_sub_add_right_eq_sub]
    exact (hSmall t ht z w).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem marked_native_forced_variational_curve [CompleteSpace Y]
    {L : ℝ → Y → Y} {H : ℝ → Y}
    (hL : ContinuousOn (fun z : Y × ℝ => L z.2 z.1) ((univ : Set Y) ×ˢ I))
    (hH : ContinuousOn H I)
    (hZero : ∀ t ∈ I, L t 0 = 0)
    (hSmall : ∀ t ∈ I, ∀ v w : Y, ‖L t v-L t w‖ ≤ (1/8:ℝ)*‖v-w‖) :
    MarkedNativeForcedVariationalCurve L H := by
  have hNorm : ContinuousOn (fun t => ‖H t‖) I := continuous_norm.comp_continuousOn hH
  have ht0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨u,_,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,ht0⟩ hNorm
  let C := ‖H u‖
  let W := marked_forced_variational_window hL hH (norm_nonneg (H u)) hZero hSmall
    (fun t ht => (isMaxOn_iff.mp hMax) t ht)
  have h0 : (0:Y) ∈ Metric.closedBall 0 (8*(C+1)/2) :=
    Metric.mem_closedBall_self (by dsimp only [C]; positivity)
  obtain ⟨hini,_,hODE⟩ := W.limit_solves_unit h0
  exact ⟨hini,hODE⟩

theorem MarkedNativeForcedVariationalCurve.uniform_forcing_bound
    {L : ℝ → Y → Y} {H : ℝ → Y}
    (h : MarkedNativeForcedVariationalCurve L H)
    (hSmall : ∀ t ∈ I, ∀ v : Y, ‖L t v‖ ≤ (1/8:ℝ)*‖v‖) {C : ℝ}
    (hC : 0 ≤ C) (hH : ∀ t ∈ I, ‖H t‖ ≤ C) :
    ∀ t ∈ I, ‖markedForcedVariationalOperator L H t‖ ≤ (8/7:ℝ)*C :=
  marked_small_applied_forced_residual_bound h.initial h.ode hSmall hC hH

end Cannas.ActualCoisotropicAffine
