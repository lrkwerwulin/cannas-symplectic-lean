import CannasHarness.Chapter17ActualVariableMetricCodifferential

/-! Native variable-metric Laplacian and star commutation on an actual
oriented real coordinate domain; no use of integrated adjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

/-- The actual dδ term, with no lower degree at degree zero. -/
def metricIncoming (G : CoordSpace d → RealMetricMatrix d) :
    {k l : ℕ} → (k+l=d) → CoordField d k → CoordField d k
  | 0, _, _, _ => 0
  | _+1, _, h, α => frameExterior (metricCodifferential G h α)

/-- The actual δd term, with no upper degree at degree d. -/
def metricOutgoing (G : CoordSpace d → RealMetricMatrix d) :
    {k l : ℕ} → (k+l=d) → CoordField d k → CoordField d k
  | _, 0, _, _ => 0
  | _, _+1, h, α => metricCodifferential G (fromLowerEdgeDegree h) (frameExterior α)

/-- Printed Δ = dδ + δd with both actual degree endpoints. -/
def metricLaplacian (G : CoordSpace d → RealMetricMatrix d)
    (h : k+l=d) (α : CoordField d k) : CoordField d k :=
  metricIncoming G h α + metricOutgoing G h α

theorem metricFieldStar_incoming (G : CoordSpace d → RealMetricMatrix d)
    (h : k+l=d) (α : CoordField d k) :
    metricFieldStar G h (metricIncoming G h α) =
      metricOutgoing G ((Nat.add_comm l k).trans h) (metricFieldStar G h α) := by
  cases k with
  | zero => exact metricFieldStar_zero G h
  | succ k => exact metricFieldStar_incoming_term_at_edge G h α

theorem metricFieldStar_outgoing (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hU : IsOpen U) (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : k+l=d) (α : CoordField d k) :
    Set.EqOn (metricFieldStar G h (metricOutgoing G h α))
      (metricIncoming G ((Nat.add_comm l k).trans h) (metricFieldStar G h α)) U := by
  cases l with
  | zero =>
    intro x hx
    exact congrFun (metricFieldStar_zero G h) x
  | succ l => exact metricFieldStar_outgoing_term_at_edge G hU hp (fromLowerEdgeDegree h) α

/-- The original commutation on a real open coordinate domain,
with one actual varying metric and no assumptions outside that domain. -/
theorem metricLaplacian_star_commutes_on_open (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hU : IsOpen U) (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : k+l=d) (α : CoordField d k) :
    Set.EqOn (metricLaplacian G ((Nat.add_comm l k).trans h) (metricFieldStar G h α))
      (metricFieldStar G h (metricLaplacian G h α)) U := by
  unfold metricLaplacian
  rw [metricFieldStar_add,metricFieldStar_incoming G h α]
  intro x hx
  rw [Pi.add_apply,Pi.add_apply,metricFieldStar_outgoing G hU hp h α hx,add_comm]

theorem metricLaplacian_eqOn_open {U : Set (CoordSpace d)} (hU : IsOpen U) (h : k+l=d)
    {G H : CoordSpace d → RealMetricMatrix d} {α β : CoordField d k}
    (hG : Set.EqOn G H U) (hα : Set.EqOn α β U) :
    Set.EqOn (metricLaplacian G h α) (metricLaplacian H h β) U := by
  have hin : Set.EqOn (metricIncoming G h α) (metricIncoming H h β) U := by
    cases k with
    | zero => exact fun _ _ => rfl
    | succ k => exact frameExterior_eqOn_open hU (metricCodifferential_eqOn_open hU h hG hα)
  have hout : Set.EqOn (metricOutgoing G h α) (metricOutgoing H h β) U := by
    cases l with
    | zero => exact fun _ _ => rfl
    | succ l =>
      exact metricCodifferential_eqOn_open hU (fromLowerEdgeDegree h) hG
        (frameExterior_eqOn_open hU hα)
  intro x hx
  exact congrArg₂ (·+·) (hin hx) (hout hx)

theorem metricLaplacian_contDiffOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d) {α : CoordField d k}
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (metricLaplacian G h α) U := by
  have hin : ContDiffOn ℝ ∞ (metricIncoming G h α) U := by
    cases k with
    | zero => exact contDiffOn_const
    | succ k =>
      exact frameExterior_contDiffOn_open hU
        (metricCodifferential_contDiffOn_open hU G h hG hp hα)
  have hout : ContDiffOn ℝ ∞ (metricOutgoing G h α) U := by
    cases l with
    | zero => exact contDiffOn_const
    | succ l =>
      exact metricCodifferential_contDiffOn_open hU G (fromLowerEdgeDegree h) hG hp
        (frameExterior_contDiffOn_open hU hα)
  exact hin.add hout

theorem metricLaplacian_star_smooth_and_commutes_on_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d) {α : CoordField d k}
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞
      (metricLaplacian G ((Nat.add_comm l k).trans h) (metricFieldStar G h α)) U ∧
    Set.EqOn (metricLaplacian G ((Nat.add_comm l k).trans h) (metricFieldStar G h α))
      (metricFieldStar G h (metricLaplacian G h α)) U :=
  ⟨metricLaplacian_contDiffOn_open hU G _ hG hp (metricFieldStar_contDiffOn G h hG hp hα),
    metricLaplacian_star_commutes_on_open G hU hp h α⟩

#print axioms metricFieldStar_incoming
#print axioms metricFieldStar_outgoing
#print axioms metricLaplacian_star_commutes_on_open
#print axioms metricLaplacian_eqOn_open
#print axioms metricLaplacian_contDiffOn_open
#print axioms metricLaplacian_star_smooth_and_commutes_on_open
end CannasHarness.Ch17HodgeStar
