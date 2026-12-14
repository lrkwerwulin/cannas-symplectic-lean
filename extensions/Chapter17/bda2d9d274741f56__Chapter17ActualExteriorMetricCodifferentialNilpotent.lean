import CannasHarness.Chapter17ActualVariableMetricCodifferential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Cannas §17.1(2): actual square-zero identities for the literal
real signed exterior and the same variable-metric codifferential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff Topology
open ContinuousAlternatingMap

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

set_option backward.isDefEq.respectTransparency true in
/-- Differentiating the true real signed exterior gives the same
continuous alternatization applied to the true second derivative. -/
theorem frameExterior_actual_fderiv_of_C2 (a : CoordField d k)
    (x : CoordSpace d) (ha : ContDiffAt ℝ 2 a x) :
    fderiv ℝ (frameExterior a) x =
      (alternatizeUncurryFinCLM (n:=k) ℝ (CoordSpace d) ℝ).comp
        (fderiv ℝ (fderiv ℝ a) x) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ a) x := ha.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ a) x := hD.differentiableAt (by simp)
  let A : (CoordSpace d →L[ℝ] CoordAlt d k) →L[ℝ] CoordAlt d (k+1) :=
    alternatizeUncurryFinCLM (n:=k) ℝ (CoordSpace d) ℝ
  change fderiv ℝ (A ∘ fderiv ℝ a) x = A.comp (fderiv ℝ (fderiv ℝ a) x)
  have he : fderiv ℝ (⇑A) (fderiv ℝ a x) = A :=
    ContinuousLinearMap.fderiv (𝕜:=ℝ) (x:=fderiv ℝ a x) A
  rw [fderiv_comp x (A.differentiableAt (x := fderiv ℝ a x)) hd, he]

theorem frameExterior_square_zero_at (a : CoordField d k)
    (x : CoordSpace d) (ha : ContDiffAt ℝ 2 a x) :
    frameExterior (frameExterior a) x = 0 := by
  change alternatizeUncurryFin (fderiv ℝ (frameExterior a) x) = 0
  rw [frameExterior_actual_fderiv_of_C2 a x ha]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (ha.isSymmSndFDerivAt (by simp))

theorem frameExterior_square_zero_on_open {U : Set (CoordSpace d)} (hU : IsOpen U)
    {a : CoordField d k} (ha : ContDiffOn ℝ 2 a U) :
    Set.EqOn (frameExterior (frameExterior a)) 0 U := by
  intro x hx
  exact frameExterior_square_zero_at a x (ha.contDiffAt (hU.mem_nhds hx))

/-- Before Hessian cancellation the actual twice signed metric
codifferential is exactly the displayed scalar times star d d star. -/
theorem metricCodifferential_square_signed_on_open
    (G : CoordSpace d → RealMetricMatrix d) {U : Set (CoordSpace d)} (hU : IsOpen U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : ((k+1)+1)+l=d) (a : CoordField d ((k+1)+1)) :
    Set.EqOn (metricCodifferential G (lowerEdgeDegree h) (metricCodifferential G h a))
      ((printedCodiffSign d (k+1) *
        (printedCodiffSign d ((k+1)+1) * (-1 : ℝ)^((k+1)*(l+1)))) •
        metricFieldStar G (mirrorEdgeDegree (lowerEdgeDegree h))
          (frameExterior (frameExterior (metricFieldStar G h a)))) U := by
  have h0 := metricFieldStar_codiff_on_edge G hp h a
  have h1 := frameExterior_eqOn_open hU h0
  rw [frameExterior_smul] at h1
  have h2 := metricFieldStar_eqOn (mirrorEdgeDegree (lowerEdgeDegree h))
    (fun _ _ => rfl : Set.EqOn G G U) h1
  rw [metricFieldStar_smul] at h2
  intro x hx
  change printedCodiffSign d (k+1) •
    metricFieldStar G (mirrorEdgeDegree (lowerEdgeDegree h))
      (frameExterior (metricFieldStar G (lowerEdgeDegree h) (metricCodifferential G h a))) x =
    (printedCodiffSign d (k+1) *
      (printedCodiffSign d ((k+1)+1) * (-1 : ℝ)^((k+1)*(l+1)))) •
      metricFieldStar G (mirrorEdgeDegree (lowerEdgeDegree h))
        (frameExterior (frameExterior (metricFieldStar G h a))) x
  rw [h2 hx]
  simp only [Pi.smul_apply,smul_smul]

/-- Only C² of the actual inner starred field is needed for
the genuine consecutive lowering edges to square to zero. -/
theorem metricCodifferential_square_zero_of_inner_C2
    (G : CoordSpace d → RealMetricMatrix d) {U : Set (CoordSpace d)} (hU : IsOpen U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : ((k+1)+1)+l=d) (a : CoordField d ((k+1)+1))
    (ha : ContDiffOn ℝ 2 (metricFieldStar G h a) U) :
    Set.EqOn (metricCodifferential G (lowerEdgeDegree h) (metricCodifferential G h a)) 0 U := by
  have ht := metricFieldStar_eqOn (mirrorEdgeDegree (lowerEdgeDegree h))
    (fun _ _ => rfl : Set.EqOn G G U) (frameExterior_square_zero_on_open hU ha)
  rw [metricFieldStar_zero] at ht
  intro x hx
  rw [metricCodifferential_square_signed_on_open G hU hp h a hx]
  change (printedCodiffSign d (k+1) *
    (printedCodiffSign d ((k+1)+1) * (-1 : ℝ)^((k+1)*(l+1)))) •
      metricFieldStar G (mirrorEdgeDegree (lowerEdgeDegree h))
        (frameExterior (frameExterior (metricFieldStar G h a))) x = 0
  rw [ht hx]
  simp

/-- In the original smooth variable-metric scope, the actual
positive metric star produces the required inner field, not a hypothesis. -/
theorem metricCodifferential_square_zero_on_open
    (G : CoordSpace d → RealMetricMatrix d) {U : Set (CoordSpace d)} (hU : IsOpen U)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : ((k+1)+1)+l=d) {a : CoordField d ((k+1)+1)} (ha : ContDiffOn ℝ ∞ a U) :
    Set.EqOn (metricCodifferential G (lowerEdgeDegree h) (metricCodifferential G h a)) 0 U := by
  have hOrder : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact metricCodifferential_square_zero_of_inner_C2 G hU hp h a
    ((metricFieldStar_contDiffOn G h hG hp ha).of_le hOrder)

#print axioms frameExterior_actual_fderiv_of_C2
#print axioms frameExterior_square_zero_at
#print axioms frameExterior_square_zero_on_open
#print axioms metricCodifferential_square_signed_on_open
#print axioms metricCodifferential_square_zero_of_inner_C2
#print axioms metricCodifferential_square_zero_on_open
end CannasHarness.Ch17HodgeStar
