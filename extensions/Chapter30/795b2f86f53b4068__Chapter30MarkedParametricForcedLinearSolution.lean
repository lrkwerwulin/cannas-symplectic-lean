import CannasHarness.Chapter30MarkedRelativeCompactClockOscillation

/-! The exact zero-initial forced linear solver, now indexed by a
parameter. Its solutions are the old actual signed-mesh Picard
selections, not an abstract family of supplied solution curves. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndY" => (Y →L[ℝ] Y)
local notation "T(" S ")" => (S ×ˢ I)

structure MarkedParametricForcedLinearData (S : Set P)
    (A : P × ℝ → EndY) (H : P × ℝ → Y) : Prop where
  coefficient : ContinuousOn A (T(S))
  forcing : ContinuousOn H (T(S))
  small : ∀ z ∈ T(S), ‖A z‖ ≤ (1/8:ℝ)

def markedParametricForcedLinearSolution
    (A : P × ℝ → EndY) (H : P × ℝ → Y) (z : P × ℝ) : Y :=
  markedForcedVariationalOperator (fun t u => A (z.1,t) u) (fun t => H (z.1,t)) z.2

variable [CompleteSpace Y]

theorem MarkedParametricForcedLinearData.actual_curve
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {p : P} : MarkedParametricForcedLinearData S A H → p ∈ S →
      MarkedNativeForcedVariationalCurve (fun t => (A (p,t) : Y → Y)) (fun t => H (p,t)) := by
  intro D hp
  have hM : MapsTo (fun t : ℝ => (p,t)) I (T(S)) := fun _ ht => ⟨hp,ht⟩
  have hc : ContinuousOn (fun t => A (p,t)) I :=
    D.coefficient.comp (continuous_const.prodMk continuous_id).continuousOn hM
  have hh : ContinuousOn (fun t => H (p,t)) I :=
    D.forcing.comp (continuous_const.prodMk continuous_id).continuousOn hM
  have hComp : ContinuousOn (fun z : Y × ℝ => A (p,z.2) z.1) ((univ : Set Y) ×ˢ I) :=
    (hc.comp continuous_snd.continuousOn (fun _ hz => hz.2)).clm_apply continuous_fst.continuousOn
  refine marked_native_forced_variational_curve hComp hh (fun _ _ => map_zero _) ?_
  intro t ht u v
  rw [← map_sub]
  exact ((A (p,t)).le_opNorm (u-v)).trans
    (mul_le_mul_of_nonneg_right (D.small (p,t) ⟨hp,ht⟩) (norm_nonneg _))

theorem MarkedParametricForcedLinearData.initial
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {p : P} : MarkedParametricForcedLinearData S A H → p ∈ S →
      markedParametricForcedLinearSolution A H (p,0) = 0 := by
  intro D hp
  exact (D.actual_curve hp).initial

theorem MarkedParametricForcedLinearData.clock_ode
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {p : P} {t : ℝ} : MarkedParametricForcedLinearData S A H → p ∈ S → t ∈ I →
      HasDerivWithinAt (fun s => markedParametricForcedLinearSolution A H (p,s))
        (A (p,t) (markedParametricForcedLinearSolution A H (p,t)) + H (p,t)) I t := by
  intro D hp ht
  exact (D.actual_curve hp).ode t ht

theorem MarkedParametricForcedLinearData.clock_continuousOn
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {p : P} : MarkedParametricForcedLinearData S A H → p ∈ S →
      ContinuousOn (fun s => markedParametricForcedLinearSolution A H (p,s)) I := by
  intro D hp t ht
  exact (D.clock_ode hp ht).continuousWithinAt

/-- Uniqueness for the complete actual clock, including both endpoints. -/
theorem MarkedParametricForcedLinearData.unique_actual_curve
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {p : P} {u : ℝ → Y} : MarkedParametricForcedLinearData S A H → p ∈ S → u 0 = 0 →
      (∀ t ∈ I, HasDerivWithinAt u (A (p,t) (u t) + H (p,t)) I t) →
      EqOn u (fun t => markedParametricForcedLinearSolution A H (p,t)) I := by
  intro D hp h₀ hU
  let v := fun t : ℝ => markedParametricForcedLinearSolution A H (p,t)
  let R := fun t : ℝ => u t-v t
  have hR₀ : R 0 = 0 := by
    change u 0-markedParametricForcedLinearSolution A H (p,0) = 0
    rw [h₀,D.initial hp,sub_zero]
  have hR (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt R (A (p,t) (R t) + (0:Y)) I t := by
    have hr := (hU t ht).sub (D.clock_ode hp ht)
    have he : A (p,t) (u t)+H (p,t)-(A (p,t) (v t)+H (p,t)) = A (p,t) (R t)+(0:Y) := by
      dsimp only [R]
      rw [map_sub,add_sub_add_right_eq_sub,add_zero]
    exact he ▸ hr
  have hb := marked_small_forced_residual_bound (L := fun t => A (p,t))
    (H := fun _ => (0:Y)) hR₀ hR (fun t ht => D.small (p,t) ⟨hp,ht⟩) le_rfl
    (fun _ _ => norm_zero.le)
  intro t ht
  have hn : ‖R t‖ ≤ 0 := by simpa only [mul_zero] using hb t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

end Cannas.ActualCoisotropicAffine
