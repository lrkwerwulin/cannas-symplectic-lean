import CannasHarness.Chapter30MarkedRelativeCompactClockOscillation
import CannasHarness.Chapter30MarkedActualMovingCoefficientRemainder

/-! True two-start comparison for the actual forced second operator Q.
The difference satisfies its literal inhomogeneous ODE. Compact
clock control of the forcing is relative to the verified block,
not a uniform continuity premise on an ambient Banach ball. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

private theorem marked_second_operator_difference_algebra (A B : EndX) (P Q : VarX) :
    markedSecondVariationLeft B Q-markedSecondVariationLeft A P =
      markedSecondVariationLeft B (Q-P)+markedSecondVariationLeft (B-A) P := by
  simp only [markedSecondVariationLeft, map_sub, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp]
  abel

private theorem marked_second_clock_sub_derivative
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : ℝ → Y} {a b : Y} {t : ℝ}
    (h1 : HasDerivWithinAt f a I t) (h2 : HasDerivWithinAt g b I t) :
    HasDerivWithinAt (fun s => f s-g s) (a-b) I t := h1.sub h2

variable [CompleteSpace X]

theorem MarkedSpatialSmallWindow.selected_second_forcing_uniform_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedSecondForcing F q t-markedSelectedSecondForcing F p t‖ < ε :=
  marked_relative_product_norm_oscillation (X := X) (Y := VarX)
    (f := fun z => markedSelectedSecondForcing F z.1 z.2) W.selected_second_forcing_continuousOn hp hε

theorem MarkedSpatialSmallWindow.selected_second_operator_two_start_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p q : X} {r M a b : ℝ}
    (W : MarkedSpatialSmallWindow F D c r)
    (hp : p ∈ Metric.closedBall c (r/2)) (hq : q ∈ Metric.closedBall c (r/2))
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : ∀ t ∈ I, ‖markedSelectedSecondVariationalOperator F p t‖ ≤ M)
    (hA : ∀ t ∈ I, ‖markedSelectedVariationalCoefficient F q t-markedSelectedVariationalCoefficient F p t‖ ≤ a)
    (hH : ∀ t ∈ I, ‖markedSelectedSecondForcing F q t-markedSelectedSecondForcing F p t‖ ≤ b) :
    ∀ t ∈ I, ‖markedSelectedSecondVariationalOperator F q t-markedSelectedSecondVariationalOperator F p t‖ ≤
      (8/7:ℝ)*(a*M+b) := by
  let A : ℝ → EndX := markedSelectedVariationalCoefficient F p
  let B : ℝ → EndX := markedSelectedVariationalCoefficient F q
  let P : ℝ → VarX := markedSelectedSecondVariationalOperator F p
  let Q : ℝ → VarX := markedSelectedSecondVariationalOperator F q
  let Hp : ℝ → VarX := markedSelectedSecondForcing F p
  let Hq : ℝ → VarX := markedSelectedSecondForcing F q
  let Z : ℝ → VarX := fun t => Q t-P t
  let L : ℝ → VarX → VarX := fun t => markedSecondVariationLeft (B t)
  let R : ℝ → VarX := fun t => markedSecondVariationLeft (B t-A t) (P t)+(Hq t-Hp t)
  have hP := W.actual_selected_second_operator_curve hp
  have hQ' := W.actual_selected_second_operator_curve hq
  have hp0 : P 0 = 0 := hP.initial
  have hq0 : Q 0 = 0 := hQ'.initial
  have h0 : Z 0 = 0 := by
    change Q 0-P 0 = 0
    rw [hp0,hq0,sub_self]
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt Z (L t (Z t)+R t) I t := by
    have h1 : HasDerivWithinAt P (markedSecondVariationLeft (A t) (P t)+Hp t) I t := hP.ode t ht
    have h2 : HasDerivWithinAt Q (markedSecondVariationLeft (B t) (Q t)+Hq t) I t := hQ'.ode t ht
    have h := marked_second_clock_sub_derivative (Y := VarX) (f := Q) (g := P)
      (a := markedSecondVariationLeft (B t) (Q t)+Hq t)
      (b := markedSecondVariationLeft (A t) (P t)+Hp t) (t := t) h2 h1
    change HasDerivWithinAt Z
      ((markedSecondVariationLeft (B t) (Q t)+Hq t)-(markedSecondVariationLeft (A t) (P t)+Hp t)) I t at h
    have hEq :
        (markedSecondVariationLeft (B t) (Q t)+Hq t)-(markedSecondVariationLeft (A t) (P t)+Hp t) =
          L t (Z t)+R t := by
      change _ = markedSecondVariationLeft (B t) (Q t-P t)+
        (markedSecondVariationLeft (B t-A t) (P t)+(Hq t-Hp t))
      rw [show (markedSecondVariationLeft (B t) (Q t)+Hq t)-(markedSecondVariationLeft (A t) (P t)+Hp t) =
          (markedSecondVariationLeft (B t) (Q t)-markedSecondVariationLeft (A t) (P t))+(Hq t-Hp t) by abel]
      rw [marked_second_operator_difference_algebra (A t) (B t) (P t) (Q t)]
      exact add_assoc (markedSecondVariationLeft (B t) (Q t-P t))
        (markedSecondVariationLeft (B t-A t) (P t)) (Hq t-Hp t)
    rwa [hEq] at h
  have hL (t : ℝ) (ht : t ∈ I) (V : VarX) : ‖L t V‖ ≤ (1/8:ℝ)*‖V‖ :=
    (marked_second_variation_left_bound (B t) V).trans
      (mul_le_mul_of_nonneg_right (W.coefficient_bound hq t ht) (norm_nonneg V))
  have hR (t : ℝ) (ht : t ∈ I) : ‖R t‖ ≤ a*M+b := by
    have hh : ‖markedSecondVariationLeft (B t-A t) (P t)‖ ≤ a*M :=
      (marked_second_variation_left_bound (B t-A t) (P t)).trans
        (mul_le_mul (hA t ht) (hQ t ht) (norm_nonneg (P t)) ha)
    exact (norm_add_le (markedSecondVariationLeft (B t-A t) (P t)) (Hq t-Hp t)).trans
      (add_le_add hh (hH t ht))
  have hn : 0 ≤ a*M+b := add_nonneg (mul_nonneg ha hM) hb
  exact marked_small_applied_forced_residual_bound (Y := VarX) (L := L) (Z := Z) (H := R) h0 hD hL hn hR

theorem MarkedSpatialSmallWindow.selected_second_operator_uniform_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedSecondVariationalOperator F q t-
        markedSelectedSecondVariationalOperator F p t‖ < ε := by
  obtain ⟨M,hM,hCap⟩ := W.selected_second_operator_norm_cap hp
  let η := ε/(2*(M+1))
  have hM' : 0 < M+1 := by linarith only [hM]
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hM')
  have hηEq : η*M+η = ε/2 := by
    calc
      _ = η*(M+1) := by ring
      _ = _ := by dsimp only [η]; field_simp [ne_of_gt hM']
  obtain ⟨a,ha,hA⟩ := W.selected_coefficient_uniform_comparison hp hη
  obtain ⟨b,hb,hH⟩ := W.selected_second_forcing_uniform_comparison hp hη
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro q hq hNear t ht
  have h₁ := hA q hq (hNear.trans_le (min_le_left _ _))
  have h₂ (t : ℝ) (ht : t ∈ I) := (hH q hq (hNear.trans_le (min_le_right _ _)) t ht).le
  have hCmp := W.selected_second_operator_two_start_comparison hp hq
    hM hη.le hη.le hCap h₁ h₂ t ht
  exact hCmp.trans_lt (by rw [hηEq]; linarith only [hε])

theorem MarkedSpatialSmallWindow.selected_second_operator_joint_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (fun z : X × ℝ => markedSelectedSecondVariationalOperator F z.1 z.2) Box(c,r) := by
  apply marked_continuousOn_of_relative_norm_estimate (X := X × ℝ) (Y := VarX)
  intro z hz ε hε
  obtain ⟨d,hd,hS⟩ := W.selected_second_operator_uniform_comparison hz.1 (half_pos hε)
  obtain ⟨d',hd',hT⟩ := marked_fixed_clock_norm_oscillation (Y := VarX)
    (W.selected_second_operator_time_continuousOn hz.1) hz.2 (half_pos hε)
  refine ⟨min d d',lt_min hd hd',?_⟩
  intro y hy hNear
  rw [Prod.norm_def] at hNear
  have hn : ‖y.1-z.1‖ < d :=
    ((le_max_left _ _).trans_lt hNear).trans_le (min_le_left _ _)
  have hn' : ‖y.2-z.2‖ < d' :=
    ((le_max_right _ _).trans_lt hNear).trans_le (min_le_right _ _)
  let V := markedSelectedSecondVariationalOperator F y.1 y.2
  let U := markedSelectedSecondVariationalOperator F z.1 y.2
  let T := markedSelectedSecondVariationalOperator F z.1 z.2
  have hU : ‖V-U‖ < ε/2 := hS y.1 hy.1 hn y.2 hy.2
  have hT' : ‖U-T‖ < ε/2 := hT y.2 hy.2 hn'
  change ‖V-T‖ < ε
  calc
    _ = ‖(V-U)+(U-T)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖V-U‖+‖U-T‖ := norm_add_le (V-U) (U-T)
    _ < ε := by linarith only [hU,hT']

end Cannas.ActualCoisotropicAffine
