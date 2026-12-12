import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.Chapter19ActualHW14ClockSquare
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.NormNum

/-! Literal Riemannian tangent velocities on the physical time interval,
the energy increase for a constant-speed path, and its exact equality
case including the stationary path missing in printed Homework 14 (4). -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

omit [IsManifold IE ∞ M] in
def bookVelocity (γ : ℝ → M) (a b t : ℝ) : TangentSpace IE (γ t) :=
  mfderivWithin IR IE γ (Icc a b) t (1:ℝ)

def bookSpeedSquared (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  let v := bookVelocity (E := E) γ a b t
  (G.metric (γ t)).bilinear v v

def bookSpeed (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  Real.sqrt (bookSpeedSquared G γ a b t)

def bookAction (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, bookSpeedSquared G γ a b t

def bookArcLength (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, bookSpeed G γ a b t

theorem bookSpeedSquared_nonneg (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b t : ℝ) :
    0 ≤ bookSpeedSquared G γ a b t := by
  by_cases h : bookVelocity (E := E) γ a b t = 0
  · simp [bookSpeedSquared,h]
  · exact ((G.metric (γ t)).positive _ h).le

theorem bookSpeed_sq (G : SmoothRiemannianMetric E M) (γ : ℝ → M) (a b t : ℝ) :
    bookSpeed G γ a b t ^ 2 = bookSpeedSquared G γ a b t :=
  Real.sq_sqrt (bookSpeedSquared_nonneg G γ a b t)

omit [IsManifold IE ∞ M] in
/-- The true manifold velocity lifts the within derivative under an actual clock. -/
theorem bookVelocity_comp_clock {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d t : ℝ}
    (hcd : c < d) (ht : t ∈ Icc c d)
    (hmap : MapsTo τ (Icc c d) (Icc a b))
    (hγ : MDifferentiableOn IR IE γ (Icc a b))
    (hτ : DifferentiableOn ℝ τ (Icc c d)) :
    bookVelocity (E := E) (γ ∘ τ) c d t =
      (derivWithin τ (Icc c d) t) • bookVelocity (E := E) γ a b (τ t) := by
  have h := mfderivWithin_comp t (hγ (τ t) (hmap ht)) (hτ t ht).mdifferentiableWithinAt
    hmap ((uniqueDiffOn_Icc hcd).uniqueMDiffOn t ht)
  rw [mfderivWithin_eq_fderivWithin] at h
  have he := congrArg (fun L : ℝ →L[ℝ] TangentSpace IE (γ (τ t)) => L (1:ℝ)) h
  change bookVelocity (E := E) (γ ∘ τ) c d t =
    (mfderivWithin IR IE γ (Icc a b) (τ t)) (derivWithin τ (Icc c d) t) at he
  rw [he]
  let D : ℝ →L[ℝ] TangentSpace IE (γ (τ t)) := mfderivWithin IR IE γ (Icc a b) (τ t)
  change D (derivWithin τ (Icc c d) t) = (derivWithin τ (Icc c d) t) • D 1
  simpa only [smul_eq_mul,mul_one] using map_smul D (derivWithin τ (Icc c d) t) (1:ℝ)

theorem bookSpeedSquared_comp_clock (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d t : ℝ}
    (hcd : c < d) (ht : t ∈ Icc c d)
    (hmap : MapsTo τ (Icc c d) (Icc a b))
    (hγ : MDifferentiableOn IR IE γ (Icc a b))
    (hτ : DifferentiableOn ℝ τ (Icc c d)) :
    bookSpeedSquared G (γ ∘ τ) c d t =
      (derivWithin τ (Icc c d) t)^2 * bookSpeedSquared G γ a b (τ t) := by
  let g := (G.metric (γ (τ t))).bilinear
  let s := derivWithin τ (Icc c d) t
  let v := bookVelocity (E := E) γ a b (τ t)
  change g (bookVelocity (E := E) (γ ∘ τ) c d t) (bookVelocity (E := E) (γ ∘ τ) c d t) = s^2 * g v v
  rw [bookVelocity_comp_clock hcd ht hmap hγ hτ]
  change g (s • v) (s • v) = s^2 * g v v
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- This law holds also for an orientation-reversing parameter. -/
theorem bookSpeed_comp_clock (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d t : ℝ}
    (hcd : c < d) (ht : t ∈ Icc c d)
    (hmap : MapsTo τ (Icc c d) (Icc a b))
    (hγ : MDifferentiableOn IR IE γ (Icc a b))
    (hτ : DifferentiableOn ℝ τ (Icc c d)) :
    bookSpeed G (γ ∘ τ) c d t =
      |derivWithin τ (Icc c d) t| * bookSpeed G γ a b (τ t) := by
  simp only [bookSpeed, bookSpeedSquared_comp_clock G hcd ht hmap hγ hτ,
    Real.sqrt_mul (sq_nonneg (derivWithin τ (Icc c d) t)), Real.sqrt_sq_eq_abs]

/-- Exact #4: the energy increases; the clock is forced to be the identity
in the equality case precisely for a path of positive constant speed. -/
theorem homework14_action_reparam_constant (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hγ : MDifferentiableOn IR IE γ (Icc a b))
    (hconst : EqOn (bookSpeedSquared G γ a b) (fun _ => k) (Icc a b))
    (hτ : ContDiffOn ℝ 1 τ (Icc a b)) (hmap : MapsTo τ (Icc a b) (Icc a b))
    (ha : τ a = a) (hb : τ b = b) :
    bookAction G γ a b ≤ bookAction G (γ ∘ τ) a b ∧
      (bookAction G (γ ∘ τ) a b = bookAction G γ a b ↔
        k = 0 ∨ EqOn τ id (Icc a b)) := by
  let q := fun t => derivWithin τ (Icc a b) t
  have hd := hτ.differentiableOn (by decide)
  have hu := uniqueDiffOn_Icc hab
  have hq : ContinuousOn q (Icc a b) := hτ.continuousOn_derivWithin hu le_rfl
  have hτd t (ht : t ∈ Icc a b) : HasDerivWithinAt τ (q t) (Icc a b) t :=
    (hd t ht).hasDerivWithinAt
  obtain ⟨hle,heq⟩ := homework14_clock_square hab hτ.continuousOn hτd hq ha hb
  have hi := homework14_clock_derivative_one_iff_id hab hτ.continuousOn hτd hq ha
  have hkn : 0 ≤ k := by
    have h := bookSpeedSquared_nonneg G γ a b a
    rw [hconst (left_mem_Icc.mpr hab.le)] at h
    exact h
  have hbase : bookAction G γ a b = (b-a)*k := by
    unfold bookAction
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    exact hconst
  have hmove : bookAction G (γ ∘ τ) a b = k * (∫ t in a..b, q t^2) := by
    unfold bookAction
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    rw [bookSpeedSquared_comp_clock G hab ht hmap hγ hd, hconst (hmap ht)]
    exact mul_comm _ _
  rw [hbase,hmove,mul_comm (b-a) k]
  refine ⟨mul_le_mul_of_nonneg_left hle hkn,?_⟩
  by_cases hk : k = 0
  · simp [hk]
  · exact (mul_right_inj' hk).trans (heq.trans hi) |>.trans (by simp [hk])

@[simp] theorem bookAction_const (G : SmoothRiemannianMetric E M) (p : M) (a b : ℝ) :
    bookAction G (fun _ => p) a b = 0 := by
  simp [bookAction,bookSpeedSquared,bookVelocity,mfderivWithin_const]

/-- The actual constant path disproves the omitted positive-speed assumption in #4. -/
theorem homework14_stationary_equality_counterexample (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ StrictMonoOn τ (Icc (0:ℝ) 1) ∧
      MapsTo τ (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ¬ EqOn τ id (Icc (0:ℝ) 1) ∧
      bookAction G ((fun _ : ℝ => p) ∘ τ) 0 1 = bookAction G (fun _ => p) 0 1 := by
  let τ : ℝ → ℝ := fun t => (t+t^2)/2
  have hm : StrictMonoOn τ (Icc (0:ℝ) 1) := by
    intro x hx y hy hxy
    dsimp only [τ]
    have hh := mul_nonneg (sub_nonneg.mpr hxy.le) (add_nonneg hx.1 hy.1)
    nlinarith
  have h0 : τ 0 = 0 := by norm_num [τ]
  have h1 : τ 1 = 1 := by norm_num [τ]
  refine ⟨τ,by dsimp only [τ]; fun_prop,hm,?_,h0,h1,?_,?_⟩
  · intro t ht
    rw [← h0,← h1]
    exact ⟨hm.monotoneOn (by norm_num) ht ht.1,hm.monotoneOn ht (by norm_num) ht.2⟩
  · intro h
    have he := h (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
    norm_num [τ] at he
  · rfl

#print axioms bookSpeed_sq
#print axioms bookVelocity_comp_clock
#print axioms bookSpeedSquared_comp_clock
#print axioms bookSpeed_comp_clock
#print axioms homework14_action_reparam_constant
#print axioms homework14_stationary_equality_counterexample

end CannasHarness.Smooth.Ch19HW14
