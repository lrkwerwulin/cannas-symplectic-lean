import CannasHarness.Chapter11HoferNativeCayleyCenterNonzeroTrueGradient

/-! One given moving point stays in the already fixed open union
provided its genuine limit belongs to it. Uniform convergence of
the actual operators aligns the same jets at those moving points.
A positive lower bound then gives nonconstancy in a true local
window. No covering of the whole plane or half-plane is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W

theorem NativeHoferCRTwoWindowC1Limit.actual_jets_at_moving_points
    {p q : P} {r s : ℝ} {K : Set W} {N : NNReal} {f : ℕ→P→W}
    {σ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRTwoWindowC1Limit p q r s K N f σ g D)
    (z : ℕ→P) (x : P) (hx : x∈ball p r∪ball q s)
    (hZ : Tendsto (fun n=>z (σ n)) atTop (𝓝 x)) :
    (∀ᶠ n in atTop,z (σ n)∈ball p r∪ball q s) ∧
    Tendsto (fun n=>fderiv ℝ (f (σ n)) (z (σ n))) atTop (𝓝 (fderiv ℝ g x)) := by
  have hU : IsOpen (ball p r∪ball q s) := isOpen_ball.union isOpen_ball
  have hStay : ∀ᶠ n in atTop,z (σ n)∈ball p r∪ball q s := hZ.eventually (hU.mem_nhds hx)
  have hClosed : ∀ᶠ n in atTop,z (σ n)∈closedBall p r∪closedBall q s :=
    hStay.mono (fun _ hm=>hm.elim (fun hl=>Or.inl (ball_subset_closedBall hl))
      (fun hr=>Or.inr (ball_subset_closedBall hr)))
  have hDC : ContinuousAt D x := by
    rcases hx with hL|hR
    · exact (h.first.derivatives_continuous x (ball_subset_closedBall hL)).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hL) ball_subset_closedBall)
    · exact (h.second.derivatives_continuous x (ball_subset_closedBall hR)).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hR) ball_subset_closedBall)
  have hDlim : Tendsto (fun n=>D (z (σ n))) atTop (𝓝 (D x)) := hDC.tendsto.comp hZ
  refine ⟨hStay,?_⟩
  rw [(h.actual_union_derivative x hx).fderiv]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hClosed,Metric.tendstoUniformlyOn_iff.mp h.one_derivative_limit _ (half_pos hε),
    Metric.tendsto_nhds.mp hDlim _ (half_pos hε)] with n hzn hU' hL
  have he : dist (fderiv ℝ (f (σ n)) (z (σ n))) (D (z (σ n)))<ε/2 := by
    rw [dist_comm]
    exact hU' _ hzn
  exact (dist_triangle _ _ _).trans_lt (by linarith)

theorem NativeHoferCRTwoWindowC1Limit.actual_nonconstant_from_moving_jet_bound
    {p q : P} {r s : ℝ} {K : Set W} {N : NNReal} {f : ℕ→P→W}
    {σ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRTwoWindowC1Limit p q r s K N f σ g D)
    (z : ℕ→P) (x : P) (hx : x∈ball p r∪ball q s)
    (hZ : Tendsto (fun n=>z (σ n)) atTop (𝓝 x)) (B : ℝ) (hB : 0<B)
    (hLower : ∀ᶠ n in atTop,B≤‖fderiv ℝ (f (σ n)) (z (σ n))‖) :
    (∀ᶠ n in atTop,z (σ n)∈ball p r∪ball q s) ∧ B≤‖fderiv ℝ g x‖ ∧
      ∀ δ>0,∃ y∈(ball p r∪ball q s)∩ball x δ,g y≠g x := by
  obtain ⟨hStay,hF⟩ := h.actual_jets_at_moving_points z x hx hZ
  have hNorm := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=B)) hF.norm hLower
  refine ⟨hStay,hNorm,?_⟩
  intro δ hδ
  by_contra! hNo
  have hU : IsOpen (ball p r∪ball q s) := isOpen_ball.union isOpen_ball
  have hS : ∀ᶠ y in 𝓝 x,y∈(ball p r∪ball q s)∩ball x δ :=
    (hU.inter isOpen_ball).mem_nhds ⟨hx,mem_ball_self hδ⟩
  have hEq : g =ᶠ[𝓝 x] (fun _=>g x) := hS.mono (fun _ hy=>hNo _ hy)
  have he : fderiv ℝ g x=0 := ((hasFDerivAt_const (g x) x).congr_of_eventuallyEq hEq).fderiv
  rw [he,norm_zero] at hNorm
  exact hB.not_ge hNorm

#print axioms NativeHoferCRTwoWindowC1Limit.actual_jets_at_moving_points
#print axioms NativeHoferCRTwoWindowC1Limit.actual_nonconstant_from_moving_jet_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
