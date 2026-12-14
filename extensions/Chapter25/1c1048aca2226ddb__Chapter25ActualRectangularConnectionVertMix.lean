import CannasHarness.Chapter25ActualRectangularConnectionNative
import CannasHarness.HW20ActualUnitaryOrbitJet
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The actual §25.2 vertical and mixed components for the rectangular
all-k row connection. The group acts on the LEFT as in the source.
Native inverse-chart derivatives convert the genuine vertical and
horizontal tangent arguments to their exact physical matrices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 930000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.Chapter25ActualRectangularConnectionVertMix

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionNative

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "IM" => (𝓘(ℝ,M))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

/-- Actual forward coordinate derivative at the point read by the
genuine chart inverse, not a chosen abstract tangent equivalence. -/
def actualRectangularConnectionToChart (C : OpenPartialHomeomorph Z M) (x : M) :
    M →L[ℝ] M := mfderiv IM IM (C : Z → M) (C.symm x)

theorem actualRectangularConnectionChartJet_read (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) (v : M) :
    actualRectangularConnectionChartJet C x (actualRectangularConnectionToChart C x v) =
      actualRowInclusionDifferential (C.symm x) v := by
  letI := actualRowLevel_isManifold ι κ
  let A := C.symm x
  have hA : A ∈ C.source := C.map_target hx
  have hCA : C A = x := C.right_inv hx
  let P : M →L[ℝ] M := actualRectangularConnectionToChart C x
  let D : M →L[ℝ] M := mfderiv IM IM (C.symm : M → Z) x
  have hp : MDifferentiableAt IM IM (C : Z → M) A :=
    (contMDiffAt_of_mem_maximalAtlas hC hA).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IM IM (C.symm : M → Z) (C A) := by
    rw [hCA]
    exact (contMDiffAt_symm_of_mem_maximalAtlas hC hx).mdifferentiableAt (by simp)
  have he : C.symm ∘ C =ᶠ[𝓝 A] (id : Z → Z) := by
    filter_upwards [C.open_source.mem_nhds hA] with B hB
    exact C.left_inv hB
  have hComp := (mfderiv_comp A hd hp).symm.trans (he.mfderiv_eq.trans mfderiv_id)
  rw [hCA] at hComp
  have hDP : D.comp P = ContinuousLinearMap.id ℝ M := hComp
  change actualRowInclusionDifferential A (D (P v)) = actualRowInclusionDifferential A v
  exact congrArg (actualRowInclusionDifferential A)
    (congrArg (fun T : M →L[ℝ] M ↦ T v) hDP)

private theorem verticalPair (A : Z) (X Y : ActualUnitarySkew ι) :
    (Y.val * A.val) * (X.val * A.val)ᴴ = -(Y.val * X.val) := by
  have hX : X.valᴴ = -X.val := X.property
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (Y.val*A.val) A.valᴴ X.valᴴ,
    Matrix.mul_assoc Y.val A.val A.valᴴ,A.property,Matrix.mul_one,hX,Matrix.mul_neg]

/-- Author's exact vertical equation dθ(X#,Y#)=[X,Y], in the actual
matrix bracket and native orbit directions at the actual original chart point. -/
theorem actualRectangularConnectionExterior_vertical (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) (X Y : N) :
    let A := C.symm x
    let P := actualRectangularConnectionToChart C x
    let X' := (actualUnitaryIdentitySkewEquiv ι X).val
    let Y' := (actualUnitaryIdentitySkewEquiv ι Y).val
    actualRectangularConnectionExteriorInChart C x
      ![P (actualUnitaryOrbitDerivative A X),P (actualUnitaryOrbitDerivative A Y)] =
      X' * Y' - Y' * X' := by
  dsimp only
  rw [actualRectangularConnectionExteriorInChart_eval C hC _ _ _ hx,
    actualRectangularConnectionChartJet_read C hC x hx,
    actualRectangularConnectionChartJet_read C hC x hx,
    actualUnitaryOrbitDerivative_coordinate,actualUnitaryOrbitDerivative_coordinate]
  rw [verticalPair,verticalPair]
  abel

private theorem mixedProducts (A : Z) (X : ActualUnitarySkew ι) (H : R)
    (hH : H * A.valᴴ = 0) :
    H * (X.val * A.val)ᴴ = 0 ∧ (X.val * A.val) * Hᴴ = 0 := by
  have hAH : A.val * Hᴴ = 0 := by
    have h := congrArg (Matrix.conjTranspose : S → S) hH
    rwa [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at h
  constructor
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc H A.valᴴ X.valᴴ,hH,Matrix.zero_mul]
  · rw [Matrix.mul_assoc X.val A.val Hᴴ,hAH,Matrix.mul_zero]

/-- Author's exact mixed zero on the original native tangent split,
in both orders. The only horizontal condition is membership in the
already verified actual horizontal complement. -/
theorem actualRectangularConnectionExterior_mixed (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) (X : N)
    (h : ActualRowHorizontal (C.symm x)) :
    let A := C.symm x
    let P := actualRectangularConnectionToChart C x
    actualRectangularConnectionExteriorInChart C x ![P (actualUnitaryOrbitDerivative A X),P h.val] = 0 ∧
    actualRectangularConnectionExteriorInChart C x ![P h.val,P (actualUnitaryOrbitDerivative A X)] = 0 := by
  let A := C.symm x
  let P := actualRectangularConnectionToChart C x
  let X' := actualUnitaryIdentitySkewEquiv ι X
  let H := actualRowInclusionDifferential A h.val
  have hH : H * A.valᴴ = 0 := actualRowHorizontal_matrix A h
  have hV : actualRectangularConnectionChartJet C x (P (actualUnitaryOrbitDerivative A X)) =
      X'.val * A.val :=
    (actualRectangularConnectionChartJet_read C hC x hx _).trans
      (actualUnitaryOrbitDerivative_coordinate A X)
  have hHor : actualRectangularConnectionChartJet C x (P h.val) = H :=
    actualRectangularConnectionChartJet_read C hC x hx _
  obtain ⟨h₁,h₂⟩ := mixedProducts A X' H hH
  constructor
  · rw [actualRectangularConnectionExteriorInChart_eval C hC _ _ _ hx,hV,hHor,h₁,h₂,sub_self]
  · rw [actualRectangularConnectionExteriorInChart_eval C hC _ _ _ hx,hV,hHor,h₁,h₂,sub_self]

#print axioms actualRectangularConnectionChartJet_read
#print axioms actualRectangularConnectionExterior_vertical
#print axioms actualRectangularConnectionExterior_mixed
end CannasHarness.Smooth.Chapter25ActualRectangularConnectionVertMix
