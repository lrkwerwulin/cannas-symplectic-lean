import CannasHarness.Chapter04MetricSpeed
import CannasHarness.Chapter04SpeedVariance
import CannasHarness.Chapter04RegularizedAction
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cannas da Silva Homework 4 item 2

Action minimization among all genuine smooth curves with the prescribed
endpoints is equivalent to constant actual speed and arc-length
minimization. Nonregular competing curves are included. Scalar
variance gives the lower bound; genuine reparametrizations of the
positive speed regularizations realize arbitrarily good upper bounds. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04MetricSpeed
open CannasHarness.Smooth.Ch04SpeedVariance
open CannasHarness.Smooth.Ch04RegularizedAction

namespace CannasHarness.Smooth.Ch04HW2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The actual smooth comparison class with the same two endpoints.
Zero velocities and constant paths are allowed. -/
def EndpointCompetitor (gamma : ℝ → M) (a b : ℝ) (delta : ℝ → M) : Prop :=
  ContMDiffOn IReal IBase ∞ delta (Icc a b) ∧ delta a = gamma a ∧ delta b = gamma b

def IsActionMinimizer (g : RiemannianMetric E M) (gamma : ℝ → M) (a b : ℝ) : Prop :=
  ∀ delta : ℝ → M, EndpointCompetitor (E := E) gamma a b delta →
    intervalAction g gamma a b ≤ intervalAction g delta a b

def IsLengthMinimizer (g : RiemannianMetric E M) (gamma : ℝ → M) (a b : ℝ) : Prop :=
  ∀ delta : ℝ → M, EndpointCompetitor (E := E) gamma a b delta →
    intervalArcLength g gamma a b ≤ intervalArcLength g delta a b

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem pointwiseMetricSquare_nonneg (g : RiemannianMetric E M) (p : M)
    (v : TangentSpace IBase p) : 0 ≤ (g p).bilinear v v := by
  by_cases hv : v = 0
  · rw [hv]
    simp
  · exact ((g p).positive v hv).le

/-- The square of the actual speed, including at zero velocity, is
smooth in the real closed interval sense. -/
theorem intervalSpeedSquared_smooth [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hgamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ (intervalSpeed g.metric gamma a b t) ^ 2) (Icc a b) := by
  refine (intervalMetricSquare_smooth g gamma hab hgamma).congr ?_
  intro t _
  exact Real.sq_sqrt
    (pointwiseMetricSquare_nonneg g.metric (gamma t) (intervalVelocity (E := E) gamma a b t))

private theorem le_ideal_of_all_regularizations {A L T : ℝ} (hT : 0 < T)
    (h : ∀ eps : ℝ, 0 < eps → A ≤ T * (L / T + eps) ^ 2) :
    A ≤ L ^ 2 / T := by
  have hG : Continuous (fun eps : ℝ ↦ L / T + eps) := continuous_const.add continuous_id
  have hF : Continuous (fun eps : ℝ ↦ T * (L / T + eps) ^ 2) :=
    continuous_const.mul (hG.pow 2)
  have hLim : Tendsto (fun eps : ℝ ↦ T * (L / T + eps) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (T * (L / T) ^ 2)) := by
    have ht : Tendsto (fun eps : ℝ ↦ T * (L / T + eps) ^ 2) (𝓝 (0 : ℝ))
        (𝓝 (T * (L / T + 0) ^ 2)) := hF.continuousAt
    simpa only [add_zero] using ht.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hpos : ∀ᶠ eps in 𝓝[>] (0 : ℝ), eps ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hle : A ≤ T * (L / T) ^ 2 :=
    le_of_tendsto_of_tendsto
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ A) (𝓝[>] (0 : ℝ)) (𝓝 A))
      hLim (hpos.mono fun eps hp ↦ h eps hp)
  have heq : T * (L / T) ^ 2 = L ^ 2 / T := by
    field_simp [hT.ne']
  exact hle.trans_eq heq

/-- Full original Homework 4 item 2, for arbitrary smooth curves
on a nondegenerate time interval in the book's smooth Riemannian
manifold convention. The comparison class is all smooth curves with
the same endpoints; neither minimizer existence nor regularity of a
competitor is assumed. -/
theorem homework_4_2_verified [FiniteDimensional ℝ E] [T2Space M]
    (g : SmoothRiemannianMetric E M) (gamma : ℝ → M) {a b : ℝ} (hab : a < b)
    (hgamma : ContMDiffOn IReal IBase ∞ gamma (Icc a b)) :
    IsActionMinimizer g.metric gamma a b ↔
      (∃ c : ℝ, ∀ t ∈ Icc a b, intervalSpeed g.metric gamma a b t = c) ∧
        IsLengthMinimizer g.metric gamma a b := by
  have hT : 0 < b - a := sub_pos.mpr hab
  have hQ (delta : ℝ → M) (hdelta : ContMDiffOn IReal IBase ∞ delta (Icc a b)) :
      ContDiffOn ℝ ∞ (fun t ↦ (intervalSpeed g.metric delta a b t) ^ 2) (Icc a b) :=
    intervalSpeedSquared_smooth g delta hab hdelta
  have hC (delta : ℝ → M) (hdelta : ContMDiffOn IReal IBase ∞ delta (Icc a b)) :
      ContinuousOn (intervalSpeed g.metric delta a b) (Icc a b) :=
    intervalSpeed_continuous_of_square g.metric delta (hQ delta hdelta).continuousOn
  have hLower (delta : ℝ → M) (hdelta : ContMDiffOn IReal IBase ∞ delta (Icc a b)) :
      intervalArcLength g.metric delta a b ^ 2 / (b - a) ≤ intervalAction g.metric delta a b :=
    squaredIntegral_le_energy (intervalSpeed g.metric delta a b) hab (hC delta hdelta)
  have hEquality :
      intervalAction g.metric gamma a b = intervalArcLength g.metric gamma a b ^ 2 / (b - a) ↔
      ∀ t ∈ Icc a b, intervalSpeed g.metric gamma a b t =
        meanSpeed (intervalSpeed g.metric gamma a b) a b :=
    energy_eq_squaredIntegral_iff (intervalSpeed g.metric gamma a b) hab (hC gamma hgamma)
  constructor
  · intro hmin
    have hComp (delta : ℝ → M) (hdelta : EndpointCompetitor (E := E) gamma a b delta) :
        intervalAction g.metric gamma a b ≤ intervalArcLength g.metric delta a b ^ 2 / (b - a) := by
      apply le_ideal_of_all_regularizations hT
      intro eps heps
      obtain ⟨tau, _, _, hA, hB, _, hSmooth, hBound⟩ :=
        exists_reparam_action_le g.metric delta hab heps hdelta.1 (hQ delta hdelta.1)
      have hNew : EndpointCompetitor (E := E) gamma a b (delta ∘ tau) :=
        ⟨hSmooth, (congrArg delta hA).trans hdelta.2.1, (congrArg delta hB).trans hdelta.2.2⟩
      exact (hmin _ hNew).trans hBound
    have hEq : intervalAction g.metric gamma a b =
        intervalArcLength g.metric gamma a b ^ 2 / (b - a) :=
      le_antisymm (hComp gamma ⟨hgamma, rfl, rfl⟩) (hLower gamma hgamma)
    refine ⟨⟨_, hEquality.mp hEq⟩, ?_⟩
    unfold IsLengthMinimizer
    intro delta hdelta
    apply (sq_le_sq₀ (intervalArcLength_nonneg g.metric gamma hab.le)
      (intervalArcLength_nonneg g.metric delta hab.le)).mp
    exact (div_le_div_iff_of_pos_right hT).mp (hEq.symm.le.trans (hComp delta hdelta))
  · rintro ⟨⟨c, hc⟩, hmin⟩
    unfold IsActionMinimizer
    intro delta hdelta
    have hLen : intervalArcLength g.metric gamma a b = (b - a) * c := calc
      _ = ∫ _ in a..b, c := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hab.le] at ht
        exact hc t ht
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hMean : meanSpeed (intervalSpeed g.metric gamma a b) a b = c := by
      change intervalArcLength g.metric gamma a b / (b - a) = c
      rw [hLen, mul_div_cancel_left₀ c hT.ne']
    have hEq := hEquality.mpr fun t ht ↦ (hc t ht).trans hMean.symm
    have hLe : intervalArcLength g.metric gamma a b ^ 2 / (b - a) ≤
        intervalArcLength g.metric delta a b ^ 2 / (b - a) :=
      (div_le_div_iff_of_pos_right hT).mpr
        ((sq_le_sq₀ (intervalArcLength_nonneg g.metric gamma hab.le)
          (intervalArcLength_nonneg g.metric delta hab.le)).mpr (hmin _ hdelta))
    exact hEq.le.trans (hLe.trans (hLower delta hdelta.1))

end CannasHarness.Smooth.Ch04HW2
