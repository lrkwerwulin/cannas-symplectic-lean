import CannasHarness.Chapter25ActualRectangularConnectionVertMix
import CannasHarness.Chapter25ActualRectangularCurvatureTraceInputs
import CannasHarness.HW20ActualRowQuotientSymplectic

/-! The actual §25.2 horizontal curvature of the original all-rank
rectangular connection, with its trace compared to the very same
original real reduced form, not to a separately named positive form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section
open Function Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTrace

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionNative
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionVertMix
open CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "S" => Matrix ι ι ℂ
local notation "IM" => (𝓘(ℝ,M))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

private def chartHorizontalLift (C : OpenPartialHomeomorph Z M) (x : M) : M →L[ℝ] M :=
  (actualRectangularConnectionToChart C x).comp
    (((actualRowOrbitRetraction (C.symm x)).ker.subtypeL).comp
      (actualRowHorizontalProjection (C.symm x)))

/-- The actual native curvature at C⁻¹x is exactly the horizontal
part of the previously checked dθ. Inputs are actual old tangents. -/
def actualRectangularCurvatureAtChart (C : OpenPartialHomeomorph Z M) (x : M) :
    M [⋀^Fin 2]→L[ℝ] S :=
  (actualRectangularConnectionExteriorInChart C x).compContinuousLinearMap (chartHorizontalLift C x)

omit [DecidableEq ι] in
private theorem matrixTwoSlots_comp (α : M [⋀^Fin 2]→L[ℝ] S)
    (L : M →L[ℝ] M) (u v : M) :
    (α.compContinuousLinearMap L) ![u,v] = α ![L u,L v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exact coordinate-free matrix value, read from the actual intrinsic
horizontal representatives; no independent curvature is substituted. -/
theorem actualRectangularCurvatureAtChart_eval (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    let A := C.symm x
    let H := actualRowInclusionDifferential A (actualRowHorizontalProjection A u).val
    let K := actualRowInclusionDifferential A (actualRowHorizontalProjection A v).val
    actualRectangularCurvatureAtChart C x ![u,v] = K * Hᴴ - H * Kᴴ := by
  dsimp only
  rw [actualRectangularCurvatureAtChart,matrixTwoSlots_comp,
    actualRectangularConnectionExteriorInChart_eval C hC _ _ _ hx]
  change actualRectangularConnectionChartJet C x (actualRectangularConnectionToChart C x
      (actualRowHorizontalProjection (C.symm x) v).val) *
      (actualRectangularConnectionChartJet C x (actualRectangularConnectionToChart C x
        (actualRowHorizontalProjection (C.symm x) u).val))ᴴ -
    actualRectangularConnectionChartJet C x (actualRectangularConnectionToChart C x
      (actualRowHorizontalProjection (C.symm x) u).val) *
      (actualRectangularConnectionChartJet C x (actualRectangularConnectionToChart C x
        (actualRowHorizontalProjection (C.symm x) v).val))ᴴ = _
  rw [actualRectangularConnectionChartJet_read C hC x hx,
    actualRectangularConnectionChartJet_read C hC x hx]

/-- The same native matrix curvature agrees across actual charts at
the very same point of the original rectangular row level. -/
theorem actualRectangularCurvatureAtChart_same_point (C D : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (hD : D ∈ maximalAtlas IM ∞ Z)
    (x y : M) (hx : x ∈ C.target) (hy : y ∈ D.target) (hxy : C.symm x = D.symm y) :
    actualRectangularCurvatureAtChart C x = actualRectangularCurvatureAtChart D y := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hV : (![v 0,v 1] : Fin 2 → M) = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hV,actualRectangularCurvatureAtChart_eval C hC x _ _ hx,
    actualRectangularCurvatureAtChart_eval D hD y _ _ hy]
  rw [hxy]

/-- The exact positive normalization in the original real reduction
convention: (1/2i) times the matrix trace is the unchanged form, not
the sign-reversed form associated with the adjoint-column J. -/
theorem actualRectangularCurvature_trace_reduced (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    let A := C.symm x
    Matrix.trace (actualRectangularCurvatureAtChart C x ![u,v]) / (2 * Complex.I) =
      ((actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)
        ![actualRowQuotientDifferential A u,actualRowQuotientDifferential A v]) : ℂ) := by
  let A := C.symm x
  let U := (actualRowHorizontalProjection A u).val
  let V := (actualRowHorizontalProjection A v).val
  let H := actualRowInclusionDifferential A U
  let K := actualRowInclusionDifferential A V
  have hω : actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)
      ![actualRowQuotientDifferential A u,actualRowQuotientDifferential A v] =
      (Matrix.trace (K * Hᴴ)).im := by
    rw [← actualRectangularHorizontal_preserves_quotientDifferential A u,
      ← actualRectangularHorizontal_preserves_quotientDifferential A v,
      actualRowQuotientPointwiseTwoForm_pullback_eval,actualRowRestrictedTwoForm_trace]
  have hK : actualRectangularCurvatureAtChart C x ![u,v] = K * Hᴴ - H * Kᴴ :=
    actualRectangularCurvatureAtChart_eval C hC x u v hx
  dsimp only
  rw [hK,actualRectangularTrace_exterior_div_twoI,hω]

/-- Equivalent real normalization, on the same original quotient
form and with arbitrary original tangent lifts. -/
theorem actualRectangularCurvature_half_im_reduced (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    let A := C.symm x
    (Matrix.trace (actualRectangularCurvatureAtChart C x ![u,v])).im / 2 =
      actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)
        ![actualRowQuotientDifferential A u,actualRowQuotientDifferential A v] := by
  let A := C.symm x
  let U := (actualRowHorizontalProjection A u).val
  let V := (actualRowHorizontalProjection A v).val
  let H := actualRowInclusionDifferential A U
  let K := actualRowInclusionDifferential A V
  have hω : actualRowQuotientPointwiseTwoForm (actualRowOrbitProject A)
      ![actualRowQuotientDifferential A u,actualRowQuotientDifferential A v] =
      (Matrix.trace (K * Hᴴ)).im := by
    rw [← actualRectangularHorizontal_preserves_quotientDifferential A u,
      ← actualRectangularHorizontal_preserves_quotientDifferential A v,
      actualRowQuotientPointwiseTwoForm_pullback_eval,actualRowRestrictedTwoForm_trace]
  have hK : actualRectangularCurvatureAtChart C x ![u,v] = K * Hᴴ - H * Kᴴ :=
    actualRectangularCurvatureAtChart_eval C hC x u v hx
  dsimp only
  rw [hK,actualRectangularTrace_exterior_half_im,hω]

#print axioms actualRectangularCurvatureAtChart_eval
#print axioms actualRectangularCurvatureAtChart_same_point
#print axioms actualRectangularCurvature_trace_reduced
#print axioms actualRectangularCurvature_half_im_reduced
end CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTrace
