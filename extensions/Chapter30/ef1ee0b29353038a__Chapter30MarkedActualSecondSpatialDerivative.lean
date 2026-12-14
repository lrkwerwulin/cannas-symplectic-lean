import CannasHarness.Chapter30MarkedActualMovingCoefficientRemainder

/-! Identify the exact Q from the prior native inhomogeneous Picard
construction with the initial-point derivative of the exact P.
The operator residual has its own literal closed-clock ODE and its
uniform remainder comes from the actual compact-path estimates. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)

private theorem marked_operator_residual_algebra (A B P R Q C : EndX) :
    B.comp R-A.comp P-(A.comp Q+C.comp P) =
      B.comp (R-P-Q)+((B-A).comp Q+(B-A-C).comp P) := by
  simp only [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]
  abel

variable [CompleteSpace X]

theorem MarkedSpatialSmallWindow.selected_operator_residual_uniform
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedVariationalOperator F q t -
          markedSelectedVariationalOperator F p t -
          markedSelectedSecondVariationalOperator F p t (q-p)‖ ≤ ε*‖q-p‖ := by
  obtain ⟨M,hM0,hM⟩ := W.selected_second_operator_norm_cap hp
  let η := ε/(4*(M+1))
  have hMpos : 0 < M+1 := by linarith only [hM0]
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hMpos)
  have hηE : η*(M+1) = ε/4 := by
    dsimp only [η]
    field_simp [ne_of_gt hMpos]
  have hηM : η*M ≤ ε/4 :=
    (mul_le_mul_of_nonneg_left (by linarith only : M ≤ M+1) hη.le).trans_eq hηE
  obtain ⟨d,hd,hA⟩ := W.selected_coefficient_uniform_comparison hp hη
  obtain ⟨d',hd',hB⟩ := W.selected_coefficient_residual_uniform hp
    (show 0 < ε/5 by linarith only [hε])
  refine ⟨min d d',lt_min hd hd',?_⟩
  intro q hq hNear
  let u := q-p
  let A : ℝ → EndX := markedSelectedVariationalCoefficient F p
  let B : ℝ → EndX := markedSelectedVariationalCoefficient F q
  let P : ℝ → EndX := markedSelectedVariationalOperator F p
  let P' : ℝ → EndX := markedSelectedVariationalOperator F q
  let Q : ℝ → VarX := markedSelectedSecondVariationalOperator F p
  let C : ℝ → EndX := fun t => markedSelectedCoefficientVariation F p t u
  let Z : ℝ → EndX := fun t => P' t-P t-Q t u
  let L : ℝ → EndX → EndX := fun t R => (B t).comp R
  let H : ℝ → EndX := fun t =>
    (B t-A t).comp (Q t u)+(B t-A t-C t).comp (P t)
  have hP := W.actual_selected_operator_curve hp
  have hP' := W.actual_selected_operator_curve hq
  have hQ := W.actual_selected_second_operator_curve hp
  have hp0 : P 0 = ContinuousLinearMap.id ℝ X := hP.initial
  have hq0 : P' 0 = ContinuousLinearMap.id ℝ X := hP'.initial
  have hQ0 : Q 0 = 0 := hQ.initial
  have h0 : Z 0 = 0 := by
    change P' 0-P 0-Q 0 u = 0
    rw [hp0,hq0,hQ0,zero_apply,sub_self,sub_zero]
  have hD (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt Z (L s (Z s)+H s) I s := by
    have h1 : HasDerivWithinAt P ((A s).comp (P s)) I s := hP.ode s hs
    have h2 : HasDerivWithinAt P' ((B s).comp (P' s)) I s := hP'.ode s hs
    have h3 : HasDerivWithinAt (fun t => Q t u)
        ((A s).comp (Q s u)+(C s).comp (P s)) I s := hQ.eval_ode u hs
    have h := (h2.sub h1).sub h3
    change HasDerivWithinAt Z
      ((B s).comp (P' s)-(A s).comp (P s)-((A s).comp (Q s u)+(C s).comp (P s))) I s at h
    exact h.congr_deriv (marked_operator_residual_algebra (A s) (B s) (P s) (P' s) (Q s u) (C s))
  have hL (s : ℝ) (hs : s ∈ I) (V : EndX) : ‖L s V‖ ≤ (1/8:ℝ)*‖V‖ :=
    (ContinuousLinearMap.opNorm_comp_le (B s) V).trans
      (mul_le_mul_of_nonneg_right (W.coefficient_bound hq s hs) (norm_nonneg V))
  have huA : ‖q-p‖ < d := hNear.trans_le (min_le_left _ _)
  have huB : ‖q-p‖ < d' := hNear.trans_le (min_le_right _ _)
  have hH (s : ℝ) (hs : s ∈ I) : ‖H s‖ ≤ (ε/2)*‖u‖ := by
    have hA₀ : ‖B s-A s‖ ≤ η := hA q hq huA s hs
    have hB₀ : ‖B s-A s-C s‖ ≤ (ε/5)*‖u‖ := hB q hq huB s hs
    have hQ₀ : ‖Q s u‖ ≤ M*‖u‖ :=
      ((Q s).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg u))
    have hP₀ : ‖P s‖ ≤ (5/4:ℝ) := hP.operator_norm_le hs
    have h₁ : ‖(B s-A s).comp (Q s u)‖ ≤ (ε/4)*‖u‖ := by
      calc
        _ ≤ ‖B s-A s‖*‖Q s u‖ := ContinuousLinearMap.opNorm_comp_le (B s-A s) (Q s u)
        _ ≤ η*(M*‖u‖) := mul_le_mul hA₀ hQ₀ (norm_nonneg (Q s u)) hη.le
        _ = (η*M)*‖u‖ := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hηM (norm_nonneg u)
    have h₂ : ‖(B s-A s-C s).comp (P s)‖ ≤ (ε/4)*‖u‖ := by
      calc
        _ ≤ ‖B s-A s-C s‖*‖P s‖ := ContinuousLinearMap.opNorm_comp_le (B s-A s-C s) (P s)
        _ ≤ ((ε/5)*‖u‖)*(5/4:ℝ) :=
          mul_le_mul hB₀ hP₀ (norm_nonneg (P s)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ ‖(B s-A s).comp (Q s u)‖+‖(B s-A s-C s).comp (P s)‖ := norm_add_le _ _
      _ ≤ (ε/4)*‖u‖+(ε/4)*‖u‖ := add_le_add h₁ h₂
      _ = _ := by ring
  have hC : 0 ≤ (ε/2)*‖u‖ := by positivity
  have hAbs := marked_small_applied_forced_residual_bound (Y := EndX)
    (L := L) (H := H) (Z := Z) h0 hD hL hC hH
  intro t ht
  change ‖Z t‖ ≤ ε*‖u‖
  refine (hAbs t ht).trans ?_
  have hn := mul_nonneg hε.le (norm_nonneg u)
  nlinarith only [hn]

theorem MarkedSpatialSmallWindow.selected_operator_hasFDerivWithinAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivWithinAt (fun q => markedSelectedVariationalOperator F q t)
      (markedSelectedSecondVariationalOperator F p t) (Metric.closedBall c (r/2)) p := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨d,hd,hN⟩ := W.selected_operator_residual_uniform hp hε
  have hδ : Metric.ball p d ∈ 𝓝[Metric.closedBall c (r/2)] p :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hd)
  filter_upwards [self_mem_nhdsWithin (s := Metric.closedBall c (r/2)),hδ] with q hq hNear
  have hNear' : ‖q-p‖ < d := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  exact hN q hq hNear' t ht

theorem MarkedSpatialSmallWindow.selected_operator_hasFDerivAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fun q => markedSelectedVariationalOperator F q t)
      (markedSelectedSecondVariationalOperator F p t) p := by
  have hN : Metric.closedBall c (r/2) ∈ 𝓝 p :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hp) Metric.ball_subset_closedBall
  exact (W.selected_operator_hasFDerivWithinAt (Metric.ball_subset_closedBall hp) ht).hasFDerivAt hN

theorem MarkedSpatialSmallWindow.selected_fderiv_hasFDerivAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    HasFDerivAt (fderiv ℝ (fun q => markedPicardLimit F q t))
      (markedSelectedSecondVariationalOperator F p t) p := by
  have h := W.selected_operator_hasFDerivAt hp ht
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
  exact (W.selected_hasFDerivAt hq ht).fderiv

end Cannas.ActualCoisotropicAffine
