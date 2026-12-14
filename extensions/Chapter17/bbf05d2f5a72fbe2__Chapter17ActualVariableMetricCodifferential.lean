import CannasHarness.Chapter17ActualMetricHodgeStarSquare
import CannasHarness.Chapter17ActualFlatHodgeLaplacianStar

/-! Cannas §17.1(2): the actual exterior derivative of metric-starred
fields and the signed adjacent degree codifferential on a true open domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff Topology

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

theorem frameExterior_eqOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    {α β : CoordField d k} (h : Set.EqOn α β U) :
    Set.EqOn (frameExterior α) (frameExterior β) U := by
  intro x hx
  have he : α =ᶠ[𝓝 x] β := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hz => h hz)
  exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin (he.fderiv_eq (𝕜:=ℝ))

theorem frameExterior_contDiffOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    {α : CoordField d k} (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (frameExterior α) U := by
  change ContDiffOn ℝ ∞ ((ContinuousAlternatingMap.alternatizeUncurryFinCLM
    (n:=k) ℝ (CoordSpace d) ℝ) ∘ fderiv ℝ α) U
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ α) U := hα.fderiv_of_isOpen hU (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=k)
    ℝ (CoordSpace d) ℝ).contDiff.comp_contDiffOn hD

/-- The actual metric star applies to each original coordinate field,
at the metric at the same coordinate point. -/
def metricFieldStar (G : CoordSpace d → RealMetricMatrix d)
    (h : k+l=d) (α : CoordField d k) : CoordField d l :=
  fun x => coordinateMetricStar h (G x) (α x)

theorem metricFieldStar_smul (G : CoordSpace d → RealMetricMatrix d)
    (h : k+l=d) (c : ℝ) (α : CoordField d k) :
    metricFieldStar G h (c • α) = c • metricFieldStar G h α := by
  funext x
  exact (coordinateMetricStarOperator h (G x)).map_smul c (α x)

theorem metricFieldStar_add (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d)
    (α β : CoordField d k) :
    metricFieldStar G h (α+β) = metricFieldStar G h α + metricFieldStar G h β := by
  funext x
  exact (coordinateMetricStarOperator h (G x)).map_add (α x) (β x)

theorem metricFieldStar_zero (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d) :
    metricFieldStar G h 0 = 0 := by
  funext x
  exact (coordinateMetricStarOperator h (G x)).map_zero

theorem metricFieldStar_eqOn {U : Set (CoordSpace d)} (h : k+l=d)
    {G H : CoordSpace d → RealMetricMatrix d} {α β : CoordField d k}
    (hG : Set.EqOn G H U) (hα : Set.EqOn α β U) :
    Set.EqOn (metricFieldStar G h α) (metricFieldStar H h β) U := by
  intro x hx
  change coordinateMetricStar h (G x) (α x) = coordinateMetricStar h (H x) (β x)
  rw [hG hx,hα hx]

theorem metricFieldStar_square_eqOn (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : k+l=d) (α : CoordField d k) :
    Set.EqOn (metricFieldStar G ((Nat.add_comm l k).trans h) (metricFieldStar G h α))
      ((-1 : ℝ)^(k*l) • α) U := by
  intro x hx
  exact coordinateMetricStar_square h (G x) (hp x hx) (α x)

theorem metricFieldStar_contDiffOn {U : Set (CoordSpace d)}
    (G : CoordSpace d → RealMetricMatrix d) (h : k+l=d) {α : CoordField d k}
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (metricFieldStar G h α) U :=
  coordinateMetricStar_contDiffOn U G α h hG hp hα

/-- Actual signed codifferential from degree k+1 to degree k;
the inner varying metric star is inside the actual derivative. -/
def metricCodifferential (G : CoordSpace d → RealMetricMatrix d)
    (h : (k+1)+l=d) (α : CoordField d (k+1)) : CoordField d k :=
  printedCodiffSign d (k+1) •
    metricFieldStar G (mirrorEdgeDegree h) (frameExterior (metricFieldStar G h α))

theorem metricCodifferential_eqOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (h : (k+1)+l=d) {G H : CoordSpace d → RealMetricMatrix d}
    {α β : CoordField d (k+1)} (hG : Set.EqOn G H U) (hα : Set.EqOn α β U) :
    Set.EqOn (metricCodifferential G h α) (metricCodifferential H h β) U := by
  have hs := metricFieldStar_eqOn (mirrorEdgeDegree h) hG
    (frameExterior_eqOn_open hU (metricFieldStar_eqOn h hG hα))
  intro x hx
  exact congrArg (fun a => printedCodiffSign d (k+1) • a) (hs hx)

theorem metricCodifferential_contDiffOn_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d) {α : CoordField d (k+1)}
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (metricCodifferential G h α) U :=
  ContDiffOn.const_smul (printedCodiffSign d (k+1)) <|
    metricFieldStar_contDiffOn G (mirrorEdgeDegree h) hG hp
      (frameExterior_contDiffOn_open hU (metricFieldStar_contDiffOn G h hG hp hα))

theorem metricFieldStar_codiff_on_edge (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : (k+1)+l=d) (α : CoordField d (k+1)) :
    Set.EqOn (metricFieldStar G (lowerEdgeDegree h) (metricCodifferential G h α))
      ((printedCodiffSign d (k+1) * (-1 : ℝ)^(k*(l+1))) •
        frameExterior (metricFieldStar G h α)) U := by
  rw [metricCodifferential,metricFieldStar_smul]
  intro x hx
  let E := frameExterior (metricFieldStar G h α)
  have hs := metricFieldStar_square_eqOn G hp (mirrorEdgeDegree h) E hx
  change printedCodiffSign d (k+1) •
    metricFieldStar G (lowerEdgeDegree h) (metricFieldStar G (mirrorEdgeDegree h) E) x =
      (printedCodiffSign d (k+1) * (-1 : ℝ)^(k*(l+1))) • E x
  rw [hs]
  simp only [Pi.smul_apply,smul_smul,Nat.mul_comm (l+1) k]

theorem metricCodiff_fieldStar_on_edge (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hU : IsOpen U) (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : (k+1)+l=d) (α : CoordField d k) :
    Set.EqOn (metricCodifferential G (mirrorEdgeDegree h) (metricFieldStar G (lowerEdgeDegree h) α))
      ((printedCodiffSign d (l+1) * (-1 : ℝ)^(k*(l+1))) •
        metricFieldStar G h (frameExterior α)) U := by
  have hE := frameExterior_eqOn_open hU
    (metricFieldStar_square_eqOn G hp (lowerEdgeDegree h) α)
  rw [frameExterior_smul] at hE
  have hS := metricFieldStar_eqOn h (fun _ _ => rfl : Set.EqOn G G U) hE
  intro x hx
  have hSx := hS hx
  change printedCodiffSign d (l+1) • metricFieldStar G h
    (frameExterior (metricFieldStar G (mirrorEdgeDegree h) (metricFieldStar G (lowerEdgeDegree h) α))) x =
      (printedCodiffSign d (l+1) * (-1 : ℝ)^(k*(l+1))) • metricFieldStar G h (frameExterior α) x
  rw [hSx,metricFieldStar_smul]
  simp only [Pi.smul_apply,smul_smul]

theorem metricFieldStar_outgoing_term_at_edge (G : CoordSpace d → RealMetricMatrix d)
    {U : Set (CoordSpace d)} (hU : IsOpen U) (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : (k+1)+l=d) (α : CoordField d k) :
    Set.EqOn (metricFieldStar G (lowerEdgeDegree h) (metricCodifferential G h (frameExterior α)))
      (frameExterior (metricCodifferential G (mirrorEdgeDegree h)
        (metricFieldStar G (lowerEdgeDegree h) α))) U := by
  have hD := frameExterior_eqOn_open hU (metricCodiff_fieldStar_on_edge G hU hp h α)
  rw [frameExterior_smul,← printedCodiffSign_mirror h] at hD
  exact (metricFieldStar_codiff_on_edge G hp h (frameExterior α)).trans hD.symm

theorem metricFieldStar_incoming_term_at_edge (G : CoordSpace d → RealMetricMatrix d)
    (h : (k+1)+l=d) (α : CoordField d (k+1)) :
    metricFieldStar G h (frameExterior (metricCodifferential G h α)) =
      metricCodifferential G (mirrorEdgeDegree h) (frameExterior (metricFieldStar G h α)) := by
  unfold metricCodifferential
  rw [frameExterior_smul,metricFieldStar_smul,printedCodiffSign_mirror h]

#print axioms frameExterior_eqOn_open
#print axioms frameExterior_contDiffOn_open
#print axioms metricFieldStar_smul
#print axioms metricFieldStar_add
#print axioms metricFieldStar_zero
#print axioms metricFieldStar_eqOn
#print axioms metricFieldStar_square_eqOn
#print axioms metricFieldStar_contDiffOn
#print axioms metricCodifferential_eqOn_open
#print axioms metricCodifferential_contDiffOn_open
#print axioms metricFieldStar_codiff_on_edge
#print axioms metricCodiff_fieldStar_on_edge
#print axioms metricFieldStar_outgoing_term_at_edge
#print axioms metricFieldStar_incoming_term_at_edge
end CannasHarness.Ch17HodgeStar
