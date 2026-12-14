import CannasHarness.Chapter17ActualVariableMetricLaplacianStar
import CannasHarness.Chapter17ActualExteriorMetricCodifferentialNilpotent

/-! Cannas §17.1: local graded commutation of d and the actual
signed varying-metric codifferential with the same Laplacian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

noncomputable section
open scoped ContDiff Topology
open ContinuousAlternatingMap

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

private theorem gradedTwoLeInfinity : (2 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

theorem frameExterior_zero_field :
    frameExterior (0 : CoordField d k) = 0 := by
  funext x
  change alternatizeUncurryFin (fderiv ℝ (0 : CoordField d k) x) = 0
  rw [fderiv_zero]
  exact (alternatizeUncurryFinCLM (n:=k) ℝ (CoordSpace d) ℝ).map_zero

/-- Local additivity only where both actual forms are differentiable. -/
theorem frameExterior_add_eqOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    {a b : CoordField d k} (ha : DifferentiableOn ℝ a U) (hb : DifferentiableOn ℝ b U) :
    Set.EqOn (frameExterior (a+b)) (frameExterior a + frameExterior b) U := by
  intro x hx
  change alternatizeUncurryFin (fderiv ℝ (a+b) x) =
    alternatizeUncurryFin (fderiv ℝ a x) + alternatizeUncurryFin (fderiv ℝ b x)
  rw [fderiv_add ((ha x hx).differentiableAt (hU.mem_nhds hx))
    ((hb x hx).differentiableAt (hU.mem_nhds hx)),alternatizeUncurryFin_add]

theorem metricCodifferential_zero_field (G : CoordSpace d → RealMetricMatrix d)
    (h : (k+1)+l=d) :
    metricCodifferential G h 0 = 0 := by
  simp [metricCodifferential,metricFieldStar_zero,frameExterior_zero_field]

theorem metricCodifferential_add_eqOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a b : CoordField d (k+1)} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    Set.EqOn (metricCodifferential G h (a+b))
      (metricCodifferential G h a + metricCodifferential G h b) U := by
  have hD := frameExterior_add_eqOn_open hU
    ((metricFieldStar_contDiffOn G h hG hp ha).differentiableOn (by simp))
    ((metricFieldStar_contDiffOn G h hG hp hb).differentiableOn (by simp))
  have hS := metricFieldStar_eqOn (mirrorEdgeDegree h) (fun _ _ => rfl : Set.EqOn G G U) hD
  rw [metricFieldStar_add] at hS
  unfold metricCodifferential
  rw [metricFieldStar_add]
  intro x hx
  change printedCodiffSign d (k+1) • metricFieldStar G (mirrorEdgeDegree h)
      (frameExterior (metricFieldStar G h a + metricFieldStar G h b)) x =
    printedCodiffSign d (k+1) • metricFieldStar G (mirrorEdgeDegree h)
      (frameExterior (metricFieldStar G h a)) x +
    printedCodiffSign d (k+1) • metricFieldStar G (mirrorEdgeDegree h)
      (frameExterior (metricFieldStar G h b)) x
  rw [hS hx]
  simp only [Pi.add_apply,smul_add]

theorem metricLaplacian_terms_contDiffOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d k} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (metricIncoming G h a) U ∧ ContDiffOn ℝ ∞ (metricOutgoing G h a) U := by
  constructor
  · cases k with
    | zero => exact contDiffOn_const
    | succ k =>
      exact frameExterior_contDiffOn_open hU
        (metricCodifferential_contDiffOn_open hU G h hG hp ha)
  · cases l with
    | zero => exact contDiffOn_const
    | succ l =>
      exact metricCodifferential_contDiffOn_open hU G (fromLowerEdgeDegree h) hG hp
        (frameExterior_contDiffOn_open hU ha)

theorem frameExterior_after_metricIncoming_zero {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d k} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (frameExterior (metricIncoming G (lowerEdgeDegree h) a)) 0 U := by
  cases k with
  | zero =>
    intro x hx
    exact congrFun (frameExterior_zero_field (d:=d) (k:=0)) x
  | succ k =>
    have hc := metricCodifferential_contDiffOn_open hU G (lowerEdgeDegree h) hG hp ha
    exact frameExterior_square_zero_on_open hU (hc.of_le gradedTwoLeInfinity)

theorem metricOutgoing_after_frameExterior_zero {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    {a : CoordField d k} (ha : ContDiffOn ℝ 2 a U) :
    Set.EqOn (metricOutgoing G h (frameExterior a)) 0 U := by
  cases l with
  | zero => exact fun _ _ => rfl
  | succ l =>
    have hz := frameExterior_square_zero_on_open hU ha
    have hδ := metricCodifferential_eqOn_open hU (fromLowerEdgeDegree h)
      (fun _ _ => rfl : Set.EqOn G G U) hz
    rw [metricCodifferential_zero_field] at hδ
    exact hδ

theorem metricCodifferential_after_metricOutgoing_zero {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d (k+1)} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (metricCodifferential G h (metricOutgoing G h a)) 0 U := by
  cases l with
  | zero =>
    intro x hx
    exact congrFun (metricCodifferential_zero_field G h) x
  | succ l =>
    exact metricCodifferential_square_zero_on_open G hU hG hp (fromLowerEdgeDegree h)
      (frameExterior_contDiffOn_open hU ha)

theorem metricIncoming_after_metricCodifferential_zero {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d (k+1)} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (metricIncoming G (lowerEdgeDegree h) (metricCodifferential G h a)) 0 U := by
  cases k with
  | zero => exact fun _ _ => rfl
  | succ k =>
    have hz := metricCodifferential_square_zero_on_open G hU hG hp h ha
    have hd := frameExterior_eqOn_open hU hz
    rw [frameExterior_zero_field] at hd
    exact hd

/-- On every actual upward edge, d commutes with the two graded
Laplacians in the given varying metric, including bottom to first. -/
theorem frameExterior_metricLaplacian_edge_commutes_on_open
    {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d k} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (frameExterior (metricLaplacian G (lowerEdgeDegree h) a))
      (metricLaplacian G h (frameExterior a)) U := by
  have hSmooth := metricLaplacian_terms_contDiffOn_open hU G (lowerEdgeDegree h) hG hp ha
  have hAdd := frameExterior_add_eqOn_open hU (hSmooth.1.differentiableOn (by simp))
    (hSmooth.2.differentiableOn (by simp))
  have hIn := frameExterior_after_metricIncoming_zero hU G h hG hp ha
  have hOut := metricOutgoing_after_frameExterior_zero hU G h (ha.of_le gradedTwoLeInfinity)
  unfold metricLaplacian
  intro x hx
  rw [hAdd hx]
  (simp only [Pi.add_apply,hIn hx,hOut hx,Pi.zero_apply,zero_add,add_zero]; rfl)

/-- On every actual downward edge the same printed signed
codifferential commutes with the actual graded Laplacians. -/
theorem metricCodifferential_metricLaplacian_edge_commutes_on_open
    {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d (k+1)} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (metricCodifferential G h (metricLaplacian G h a))
      (metricLaplacian G (lowerEdgeDegree h) (metricCodifferential G h a)) U := by
  have hSmooth := metricLaplacian_terms_contDiffOn_open hU G h hG hp ha
  have hAdd := metricCodifferential_add_eqOn_open hU G h hG hp hSmooth.1 hSmooth.2
  have hIn := metricIncoming_after_metricCodifferential_zero hU G h hG hp ha
  have hOut := metricCodifferential_after_metricOutgoing_zero hU G h hG hp ha
  unfold metricLaplacian
  intro x hx
  rw [hAdd hx]
  (simp only [Pi.add_apply,hIn hx,hOut hx,Pi.zero_apply,zero_add,add_zero]; rfl)

theorem frameExterior_preserves_metric_harmonic_on_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d k} (ha : ContDiffOn ℝ ∞ a U)
    (hh : Set.EqOn (metricLaplacian G (lowerEdgeDegree h) a) 0 U) :
    Set.EqOn (metricLaplacian G h (frameExterior a)) 0 U := by
  have hd := frameExterior_eqOn_open hU hh
  rw [frameExterior_zero_field] at hd
  exact (frameExterior_metricLaplacian_edge_commutes_on_open hU G h hG hp ha).symm.trans hd

theorem metricCodifferential_preserves_metric_harmonic_on_open
    {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    {a : CoordField d (k+1)} (ha : ContDiffOn ℝ ∞ a U)
    (hh : Set.EqOn (metricLaplacian G h a) 0 U) :
    Set.EqOn (metricLaplacian G (lowerEdgeDegree h) (metricCodifferential G h a)) 0 U := by
  have hd := metricCodifferential_eqOn_open hU h (fun _ _ => rfl : Set.EqOn G G U) hh
  rw [metricCodifferential_zero_field] at hd
  exact (metricCodifferential_metricLaplacian_edge_commutes_on_open hU G h hG hp ha).symm.trans hd

#print axioms frameExterior_zero_field
#print axioms frameExterior_add_eqOn_open
#print axioms metricCodifferential_zero_field
#print axioms metricCodifferential_add_eqOn_open
#print axioms metricLaplacian_terms_contDiffOn_open
#print axioms frameExterior_after_metricIncoming_zero
#print axioms metricOutgoing_after_frameExterior_zero
#print axioms metricCodifferential_after_metricOutgoing_zero
#print axioms metricIncoming_after_metricCodifferential_zero
#print axioms frameExterior_metricLaplacian_edge_commutes_on_open
#print axioms metricCodifferential_metricLaplacian_edge_commutes_on_open
#print axioms frameExterior_preserves_metric_harmonic_on_open
#print axioms metricCodifferential_preserves_metric_harmonic_on_open
end CannasHarness.Ch17HodgeStar
