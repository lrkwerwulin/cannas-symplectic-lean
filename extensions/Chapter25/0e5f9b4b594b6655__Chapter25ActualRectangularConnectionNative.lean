import CannasHarness.Chapter25ActualRectangularConnectionCalculus
import CannasHarness.HW20ActualRowTransverse
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The original all-rank rectangular Stiefel connection in genuine
native row charts. Exterior evaluation uses only the actual physical
matrix section, native chart differential and the verified real calculus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.Chapter25ActualRectangularConnectionNative

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowRelativeMatrix
open CannasHarness.Smooth.Chapter25ActualRectangularConnectionCalculus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IR" => (𝓘(ℝ,R))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

/-- The actual connection represented as a matrix-valued native one-form.
Its value is precisely the existing skew-valued retraction. -/
def actualRectangularConnection (A : Z) : M →L[ℝ] S :=
  ((actualRowRelativeMatrixBilinear ι κ).flip A.val).comp (actualRowInclusionDifferential A)

theorem actualRectangularConnection_eval (A : Z) (v : M) :
    actualRectangularConnection A v = actualRowInclusionDifferential A v * A.valᴴ := rfl

theorem actualRectangularConnection_retraction (A : Z) (v : M) :
    actualRectangularConnection A v =
      (actualUnitaryIdentitySkewEquiv ι (actualRowOrbitRetraction A v)).val :=
  (actualRowOrbitRetraction_matrix A v).symm

/-- Physical matrix inverse of the old native row chart. -/
def actualRectangularConnectionChartFrame (C : OpenPartialHomeomorph Z M) : M → R :=
  (Subtype.val : Z → R) ∘ C.symm

/-- Actual ambient tangent after the native chart inverse. -/
def actualRectangularConnectionChartJet (C : OpenPartialHomeomorph Z M) (x : M) :
    M →L[ℝ] R :=
  (actualRowInclusionDifferential (C.symm x)).comp (mfderiv IM IM (C.symm : M → Z) x)

theorem actualRectangularConnectionChartFrame_smooth (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) :
    ContDiffOn ℝ ∞ (actualRectangularConnectionChartFrame C) C.target := by
  letI := actualRowLevel_isManifold ι κ
  exact ((actualRowLevel_inclusion_smooth ι κ).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hC)).contDiffOn

theorem actualRectangularConnectionChartJet_eq_fderiv (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) :
    actualRectangularConnectionChartJet C x = fderiv ℝ (actualRectangularConnectionChartFrame C) x := by
  letI := actualRowLevel_isManifold ι κ
  have hS : MDifferentiableAt IM IM (C.symm : M → Z) x :=
    (contMDiffAt_symm_of_mem_maximalAtlas hC hx).mdifferentiableAt (by simp)
  have hI : MDifferentiableAt IM IR (Subtype.val : Z → R) (C.symm x) :=
    (actualRowLevel_inclusion_smooth ι κ (C.symm x)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  exact (mfderiv_comp x hI hS).symm

/-- The pullback coefficient of precisely the original native field,
using the actual inverse-chart derivative. -/
def actualRectangularConnectionInChart (C : OpenPartialHomeomorph Z M) (x : M) :
    M →L[ℝ] S :=
  (actualRectangularConnection (C.symm x)).comp (mfderiv IM IM (C.symm : M → Z) x)

theorem actualRectangularConnectionInChart_eq (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x : M) (hx : x ∈ C.target) :
    actualRectangularConnectionInChart C x =
      actualRectangularConnectionCoefficient (actualRectangularConnectionChartFrame C) x := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = actualRectangularConnectionChartJet C x v *
        (actualRectangularConnectionChartFrame C x)ᴴ := rfl
    _ = fderiv ℝ (actualRectangularConnectionChartFrame C) x v *
        (actualRectangularConnectionChartFrame C x)ᴴ :=
      congrArg (fun D : M →L[ℝ] R ↦ D v * (actualRectangularConnectionChartFrame C x)ᴴ)
        (actualRectangularConnectionChartJet_eq_fderiv C hC x hx)
    _ = _ := rfl

theorem actualRectangularConnectionInChart_smooth (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) :
    ContDiffOn ℝ ∞ (actualRectangularConnectionInChart C) C.target :=
  (actualRectangularConnectionCoefficient_smooth C.open_target
    (actualRectangularConnectionChartFrame_smooth C hC)).congr
      (fun x hx ↦ actualRectangularConnectionInChart_eq C hC x hx)

/-- The genuine local exterior derivative of this exact native one-form. -/
def actualRectangularConnectionExteriorInChart (C : OpenPartialHomeomorph Z M) (x : M) :
    M [⋀^Fin 2]→L[ℝ] S :=
  actualRectangularExteriorOne (actualRectangularConnectionInChart C) x

theorem actualRectangularConnectionExteriorInChart_eval (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    actualRectangularConnectionExteriorInChart C x ![u,v] =
      actualRectangularConnectionChartJet C x v * (actualRectangularConnectionChartJet C x u)ᴴ -
      actualRectangularConnectionChartJet C x u * (actualRectangularConnectionChartJet C x v)ᴴ := by
  let F := actualRectangularConnectionChartFrame C
  have hF : ContDiffAt ℝ ∞ F x :=
    (actualRectangularConnectionChartFrame_smooth C hC).contDiffAt (C.open_target.mem_nhds hx)
  have he : actualRectangularConnectionInChart C =ᶠ[𝓝 x]
      actualRectangularConnectionCoefficient F := by
    filter_upwards [C.open_target.mem_nhds hx] with y hy
    exact actualRectangularConnectionInChart_eq C hC y hy
  calc
    _ = actualRectangularExteriorOne (actualRectangularConnectionCoefficient F) x ![u,v] := by
      unfold actualRectangularConnectionExteriorInChart actualRectangularExteriorOne
      rw [he.fderiv_eq]
    _ = fderiv ℝ F x v * (fderiv ℝ F x u)ᴴ - fderiv ℝ F x u * (fderiv ℝ F x v)ᴴ :=
      actualRectangularConnectionExterior_eval hF u v
    _ = _ := by rw [actualRectangularConnectionChartJet_eq_fderiv C hC x hx]

/-- The actual local exterior has values in the genuine matrix Lie
algebra: its ambient representative is skew-Hermitian in every slot. -/
theorem actualRectangularConnectionExteriorInChart_skew (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    (actualRectangularConnectionExteriorInChart C x ![u,v])ᴴ =
      -(actualRectangularConnectionExteriorInChart C x ![u,v]) := by
  rw [actualRectangularConnectionExteriorInChart_eval C hC x u v hx]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,neg_sub]

#print axioms actualRectangularConnection_retraction
#print axioms actualRectangularConnectionChartJet_eq_fderiv
#print axioms actualRectangularConnectionInChart_eq
#print axioms actualRectangularConnectionInChart_smooth
#print axioms actualRectangularConnectionExteriorInChart_eval
#print axioms actualRectangularConnectionExteriorInChart_skew
end CannasHarness.Smooth.Chapter25ActualRectangularConnectionNative
