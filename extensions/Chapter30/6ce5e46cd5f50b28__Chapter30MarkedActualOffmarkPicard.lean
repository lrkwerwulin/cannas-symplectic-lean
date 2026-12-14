import CannasHarness.Chapter30MarkedPicardIntegralFixedPoint

/-! Actual per-initial closed-unit-clock solution for the original
signed relative pencil. The common closed ball is obtained from the
proved full marked jet and true buffered domain, the solution is the
actual limit of the signed Picard integrals, and the same-radius true
invariant margin follows by translating the genuine solved curve.
No joint smoothness, time-one inverse, or symplectic transport. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)

local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

omit [CompleteSpace E] [CompleteSpace N] in
theorem exists_actual_marked_picard_ball
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, Metric.closedBall c r ×ˢ K ⊆ D ∧ MarkedPicardBallWindow F D c r := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  let D := markedPencilLocus B δ (markedRadialCore O)
  obtain ⟨r,hr,hD,_,hL,hSpeed⟩ :=
    exists_actual_marked_buffered_spatial_lipschitz ρ η h hx (by norm_num : (0:ℝ) < 1/4)
  have hTime : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  refine ⟨r,hD,⟨hr,fun _ hq => hD ⟨hq.1,hTime hq.2⟩,h.fieldSmooth.continuousOn,?_,?_⟩⟩
  · intro q hq t ht
    have hnorm : ‖q-c‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hq
    calc
      ‖F (q,t)‖ ≤ (1/4:ℝ)*‖q-c‖ := hSpeed q hq t (hTime ht)
      _ ≤ (1/4:ℝ)*r := mul_le_mul_of_nonneg_left hnorm (by norm_num)
      _ = r/4 := by ring
  · intro t ht
    exact hL t (hTime ht)

theorem actual_marked_picard_invariant_margin
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {c p : V} {r : ℝ}
    (W : MarkedPicardBallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r)
    (hp : p ∈ markedInvariantCurveEntry RR c r) :
    MapsTo (markedPicardLimit (markedRelativeMoserVector B δ α) p) I (markedInvariantCurveMargin RR c r) := by
  let F := markedRelativeMoserVector B δ α
  let γ := markedPicardLimit F p
  have hpBall : p ∈ Metric.closedBall c (r/2) :=
    Metric.ball_subset_closedBall (compactLinearInvariantCore_subset RR _ hp)
  obtain ⟨hStart,hPath,hODE⟩ := W.limit_solves_unit hpBall
  have hJoint : MapsTo (fun s : ℝ => (γ s,s)) I (markedPencilLocus B δ (markedRadialCore O)) :=
    W.path_in_domain hPath
  intro t ht g
  have hgODE (u : ℝ) (hu : u ∈ I) :
      HasDerivWithinAt (fun s => RR g (γ s)) (F (RR g (γ u),u)) I u := by
    let L : V →L[ℝ] V := (RR g).toContinuousLinearMap
    have hL : HasFDerivAt L L (γ u) := L.hasFDerivAt
    have hv := hL.comp_hasDerivWithinAt u (hODE u hu)
    change HasDerivWithinAt (fun s => RR g (γ s)) (RR g (F (γ u,u))) I u at hv
    have hCov : F (RR g (γ u),u) = RR g (F (γ u,u)) := h.fieldCovariance g (γ u) u (hJoint hu)
    rwa [← hCov] at hv
  have h0 : ‖RR g (γ 0)-c‖ < r/2 := by
    change γ 0 = p at hStart
    have hg : RR g p ∈ Metric.ball c (r/2) := hp g
    simpa only [hStart,Metric.mem_ball,dist_eq_norm] using hg
  have hSpeed (u : ℝ) (hu : u ∈ I) (hq : RR g (γ u) ∈ Metric.closedBall c r) :
      ‖F (RR g (γ u),u)‖ ≤ r/4 := W.speed _ hq u hu
  exact Metric.mem_ball.2 (by
    rw [dist_eq_norm]
    exact marked_first_hit_closedBall_barrier W.radiusPos hgODE h0 hSpeed t ht)

section ActualInitialOpen

variable [TopologicalSpace G] [CompactSpace G]

/-- Genuine actual off-mark existence on one common open invariant
entry. Every initial point there has a curve on the full original
unit clock, whose values remain in the same-radius invariant margin.
All curves are the literal signed Picard limits; no supplied curves
or local-flow family enter the hypotheses. -/
theorem exists_actual_marked_open_entry_picard_solutions
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r > 0, Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      ∀ p ∈ markedInvariantCurveEntry RR c r,
        let γ := markedPicardLimit F p
        γ 0 = p ∧ ContinuousOn γ I ∧ MapsTo γ I (markedInvariantCurveMargin RR c r) ∧
        EqOn γ (markedPicardUpdate F p γ) I ∧ markedUnitCurveSolves F γ := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  let D := markedPencilLocus B δ (markedRadialCore O)
  obtain ⟨r,hD,W⟩ := exists_actual_marked_picard_ball ρ η h hx
  have hAct : Continuous (fun z : G × V => RR z.1 z.2) :=
    splitLinearRepresentation_continuous ρ η hρ hη
  have hOpen : IsOpen (markedInvariantCurveEntry RR c r) :=
    compactLinearInvariantCore_isOpen RR _ hAct Metric.isOpen_ball
  have hCenter : c ∈ markedInvariantCurveEntry RR c r := by
    intro g
    have hEq : RR g c = c := by
      change RR g (x,0) = (x,0)
      rw [splitLinearRepresentation_apply,hFix g,map_zero]
    rw [hEq]
    exact Metric.mem_ball_self (half_pos W.radiusPos)
  refine ⟨r,W.radiusPos,hD,hOpen,hCenter,?_⟩
  intro p hp
  have hpBall : p ∈ Metric.closedBall c (r/2) :=
    Metric.ball_subset_closedBall (compactLinearInvariantCore_subset RR _ hp)
  obtain ⟨h0,hP,hODE⟩ := W.limit_solves_unit hpBall
  exact ⟨h0,hP.1,actual_marked_picard_invariant_margin ρ η h W hp,
    W.limit_integral_fixed_point hpBall,hODE⟩

end ActualInitialOpen
end Cannas.ActualCoisotropicAffine
