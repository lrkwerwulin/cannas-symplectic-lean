import CannasHarness.Chapter25ActualRectangularConnectionVertMix

/-! Independent literal audit of the actual native chart jet and of the
source's vertical sign and mixed zero in the original left convention. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.Chapter25ActualRectangularConnectionRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionNative
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionVertMix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "R" => Matrix ι κ ℂ
local notation "IM" => (𝓘(ℝ,M))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

theorem literal_native_exterior (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    let D : M →L[ℝ] M := mfderiv IM IM (C.symm : M → Z) x
    let H : R := actualRowInclusionDifferential (C.symm x) (D u)
    let K : R := actualRowInclusionDifferential (C.symm x) (D v)
    actualRectangularConnectionExteriorInChart C x ![u,v] = K * Hᴴ - H * Kᴴ :=
  actualRectangularConnectionExteriorInChart_eval C hC x u v hx

theorem literal_source_vertical_bracket (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) (X Y : N) :
    let A := C.symm x
    let P : M →L[ℝ] M := mfderiv IM IM (C : Z → M) A
    let X' := (actualUnitaryIdentitySkewEquiv ι X).val
    let Y' := (actualUnitaryIdentitySkewEquiv ι Y).val
    actualRectangularConnectionExteriorInChart C x
      ![P (actualUnitaryOrbitDerivative A X),P (actualUnitaryOrbitDerivative A Y)] =
      X' * Y' - Y' * X' :=
  actualRectangularConnectionExterior_vertical C hC x hx X Y

theorem literal_source_mixed_zero (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target)
    (X : N) (h : ActualRowHorizontal (C.symm x)) :
    let A := C.symm x
    let P : M →L[ℝ] M := mfderiv IM IM (C : Z → M) A
    actualRectangularConnectionExteriorInChart C x ![P (actualUnitaryOrbitDerivative A X),P h.val] = 0 :=
  (actualRectangularConnectionExterior_mixed C hC x hx X h).1

#print axioms literal_native_exterior
#print axioms literal_source_vertical_bracket
#print axioms literal_source_mixed_zero
end CannasHarness.Smooth.Chapter25ActualRectangularConnectionRaw
