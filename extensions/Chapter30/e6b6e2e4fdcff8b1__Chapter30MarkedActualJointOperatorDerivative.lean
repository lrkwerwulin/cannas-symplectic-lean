import CannasHarness.Chapter30MarkedActualSecondOperatorContinuity
import CannasHarness.Chapter30MarkedActualSecondSpatialDerivative

/-! The complete differential of the literal operator P in starting
point and clock. The time first-order remainder is based at the
true fixed reference start. The already uniform spatial remainder
permits evaluating its perturbation at the moving clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 440000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)

private theorem marked_fixed_clock_derivative_remainder
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {v : Y} {t : ℝ} (hv : HasDerivWithinAt f v I t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ s ∈ I, ‖s-t‖ < d → ‖f s-f t-(s-t) • v‖ ≤ ε*‖s-t‖ := by
  have hO := hasDerivWithinAt_iff_isLittleO.mp hv
  rw [Asymptotics.isLittleO_iff] at hO
  have hE : {s : ℝ | ‖f s-f t-(s-t) • v‖ ≤ ε*‖s-t‖} ∈ 𝓝[I] t := hO (c := ε) hε
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp hE
  refine ⟨d,hd,?_⟩
  intro s hs hNear
  exact hD ⟨Metric.mem_ball.2 ((dist_eq_norm s t).trans_lt hNear),hs⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

def markedSelectedOperatorClockEvaluation (F : X × ℝ → X) (z : X × ℝ) : EndX :=
  markedSelectedVariationalOperator F z.1 z.2

def markedSelectedOperatorClockVelocity (F : X × ℝ → X) (z : X × ℝ) : EndX :=
  (markedSelectedVariationalCoefficient F z.1 z.2).comp (markedSelectedOperatorClockEvaluation F z)

def markedSelectedOperatorClockDifferential (F : X × ℝ → X) (z : X × ℝ) :
    X × ℝ →L[ℝ] EndX :=
  (markedSelectedSecondVariationalOperator F z.1 z.2).comp (ContinuousLinearMap.fst ℝ X ℝ)+
    (ContinuousLinearMap.snd ℝ X ℝ).smulRight (markedSelectedOperatorClockVelocity F z)

theorem marked_selected_operator_clock_differential_apply (F : X × ℝ → X) (z u : X × ℝ) :
    markedSelectedOperatorClockDifferential F z u =
      markedSelectedSecondVariationalOperator F z.1 z.2 u.1+u.2 • markedSelectedOperatorClockVelocity F z := by
  simp [markedSelectedOperatorClockDifferential]

private theorem marked_joint_operator_increment_algebra (Pq Pp P₀ V : EndX)
    (Q₁ Q₀ : VarX) (u : X) (τ : ℝ) :
    Pq-P₀-(Q₀ u+τ • V) = (Pq-Pp-Q₁ u)+(Q₁-Q₀) u+(Pp-P₀-τ • V) := by
  rw [sub_apply]
  abel

variable [CompleteSpace X]

theorem MarkedSpatialSmallWindow.selected_operator_clock_velocity_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (markedSelectedOperatorClockVelocity F) Box(c,r) := by
  let j : X × ℝ → X × ℝ := fun z => (markedPicardLimit F z.1 z.2,z.2)
  have hj : ContinuousOn j Box(c,r) :=
    W.picard.limit_joint_lipschitz.continuousOn.prodMk continuous_snd.continuousOn
  have hMap : MapsTo j Box(c,r) D :=
    fun _ hz => W.picard.path_in_domain (W.picard.limit_path hz.1) hz.2
  have hA : ContinuousOn (fun z : X × ℝ => markedSelectedVariationalCoefficient F z.1 z.2) Box(c,r) :=
    (marked_spatial_variation_continuousOn W.domainOpen W.fieldSmooth).comp hj hMap
  exact hA.clm_comp W.selected_operator_continuousOn

theorem MarkedSpatialSmallWindow.selected_operator_clock_differential_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (markedSelectedOperatorClockDifferential F) Box(c,r) := by
  let A := ContinuousLinearMap.fst ℝ X ℝ
  let B : EndX →L[ℝ] (X × ℝ →L[ℝ] EndX) :=
    ContinuousLinearMap.smulRightL ℝ (X × ℝ) EndX (ContinuousLinearMap.snd ℝ X ℝ)
  have hS : ContinuousOn (fun _ : X × ℝ => A) Box(c,r) := continuousOn_const
  have hQ := W.selected_second_operator_joint_continuousOn.clm_comp hS
  have hV := B.continuous.comp_continuousOn W.selected_operator_clock_velocity_continuousOn
  exact hQ.add hV

theorem MarkedSpatialSmallWindow.selected_operator_joint_hasFDerivWithinAt
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) {z : X × ℝ} (hz : z ∈ Box(c,r)) :
    HasFDerivWithinAt (markedSelectedOperatorClockEvaluation F)
      (markedSelectedOperatorClockDifferential F z) Box(c,r) z := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let a := ε/3
  have ha : 0 < a := by dsimp only [a]; linarith only [hε]
  obtain ⟨d,hd,hD⟩ := W.selected_operator_residual_uniform hz.1 ha
  obtain ⟨e,he,hQ⟩ := marked_fixed_clock_norm_oscillation (Y := VarX)
    (W.selected_second_operator_time_continuousOn hz.1) hz.2 ha
  let P₀ : ℝ → EndX := markedSelectedVariationalOperator F z.1
  let V := markedSelectedOperatorClockVelocity F z
  have hV : HasDerivWithinAt P₀ V I z.2 := (W.actual_selected_operator_curve hz.1).ode z.2 hz.2
  obtain ⟨d',hd',hT⟩ := marked_fixed_clock_derivative_remainder (Y := EndX) (f := P₀) (v := V) hV ha
  let ρ := min d (min e d')
  have hρ : 0 < ρ := lt_min hd (lt_min he hd')
  have hN : Metric.ball z ρ ∈ 𝓝[Box(c,r)] z := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hρ)
  filter_upwards [self_mem_nhdsWithin (s := Box(c,r)),hN] with y hy hNear
  let u := y.1-z.1
  let τ := y.2-z.2
  have hn : ‖y-z‖ < ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hNear
  have hu : ‖u‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hτ : ‖τ‖ ≤ ‖y-z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have huD : ‖u‖ < d := (hu.trans_lt hn).trans_le (min_le_left _ _)
  have hτE : ‖τ‖ < e :=
    (hτ.trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτD : ‖τ‖ < d' :=
    (hτ.trans_lt hn).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let Pq := markedSelectedVariationalOperator F y.1 y.2
  let Pp := P₀ y.2
  let Q₁ := markedSelectedSecondVariationalOperator F z.1 y.2
  let Q₀ := markedSelectedSecondVariationalOperator F z.1 z.2
  have h₁ : ‖Pq-Pp-Q₁ u‖ ≤ a*‖u‖ := hD y.1 hy.1 huD y.2 hy.2
  have h₂ : ‖(Q₁-Q₀) u‖ ≤ a*‖u‖ :=
    ((Q₁-Q₀).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hQ y.2 hy.2 hτE).le (norm_nonneg u))
  have h₃ : ‖Pp-P₀ z.2-τ • V‖ ≤ a*‖τ‖ := hT y.2 hy.2 hτD
  rw [marked_selected_operator_clock_differential_apply]
  change ‖Pq-P₀ z.2-(Q₀ u+τ • V)‖ ≤ ε*‖y-z‖
  rw [marked_joint_operator_increment_algebra Pq Pp (P₀ z.2) V Q₁ Q₀ u τ]
  calc
    _ ≤ ‖Pq-Pp-Q₁ u‖+‖(Q₁-Q₀) u‖+‖Pp-P₀ z.2-τ • V‖ :=
      (norm_add_le ((Pq-Pp-Q₁ u)+(Q₁-Q₀) u) (Pp-P₀ z.2-τ • V)).trans
        (add_le_add (norm_add_le (Pq-Pp-Q₁ u) ((Q₁-Q₀) u)) le_rfl)
    _ ≤ a*‖u‖+a*‖u‖+a*‖τ‖ := add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ a*‖y-z‖+a*‖y-z‖+a*‖y-z‖ := by
      have hu' := mul_le_mul_of_nonneg_left hu ha.le
      have hτ' := mul_le_mul_of_nonneg_left hτ ha.le
      exact add_le_add (add_le_add hu' hu') hτ'
    _ = _ := by dsimp only [a]; ring

end Cannas.ActualCoisotropicAffine
