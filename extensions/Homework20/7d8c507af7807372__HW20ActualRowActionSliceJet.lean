import CannasHarness.HW20ActualRowGaugeSlice
import CannasHarness.HW20ActualRowLevel
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual HW20(1) action times the native transverse slice: exact
Fréchet block in the already constructed original row chart, with
the stock unitary identity chart and physical left multiplication. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowActionSliceJet

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "S" => Matrix ι ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ

/-- The exact stock unitary identity chart already used by the accepted
square Gram atlas, on the original matrix subtype. -/
def actualUnitaryIdentityChart (ι : Type*) [Fintype ι] [DecidableEq ι] :
    OpenPartialHomeomorph (Matrix.unitaryGroup ι ℂ) (ActualRowFixedModel ι ι) :=
  actualUnitaryGramChart (actualRowChosenFixedChart (actualUnitarySquare (1 : Matrix.unitaryGroup ι ℂ)))

def actualUnitaryIdentityMatrixParameter (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ActualRowFixedModel ι ι → Matrix ι ι ℂ :=
  actualRowChosenMatrixParameter (actualUnitarySquare (1 : Matrix.unitaryGroup ι ℂ))

theorem actualUnitaryIdentityChart_one_source : (1 : G) ∈ (actualUnitaryIdentityChart ι).source :=
  actualRowChooseChart_source (actualUnitarySquare (1 : G))

theorem actualUnitaryIdentityChart_one : actualUnitaryIdentityChart ι (1 : G) = 0 :=
  actualRowChosenFixedChart_center (actualUnitarySquare (1 : G))

theorem actualUnitaryIdentityChart_zero_target : (0 : N) ∈ (actualUnitaryIdentityChart ι).target := by
  rw [← actualUnitaryIdentityChart_one (ι := ι)]
  exact (actualUnitaryIdentityChart ι).map_source (actualUnitaryIdentityChart_one_source (ι := ι))

theorem actualUnitaryIdentityChart_symm_zero : (actualUnitaryIdentityChart ι).symm (0 : N) = 1 := by
  rw [← actualUnitaryIdentityChart_one]
  exact (actualUnitaryIdentityChart ι).left_inv actualUnitaryIdentityChart_one_source

theorem actualUnitaryIdentityMatrixParameter_val (x : N)
    (hx : x ∈ (actualUnitaryIdentityChart ι).target) :
    ((actualUnitaryIdentityChart ι).symm x).val = actualUnitaryIdentityMatrixParameter ι x := by
  exact actualRowFixedChart_symm_value (actualRowChooseChart (actualUnitarySquare (1 : G))) x hx

theorem actualUnitaryIdentityMatrixParameter_center :
    actualUnitaryIdentityMatrixParameter ι (0 : N) = (1 : S) :=
  actualRowChosenMatrixParameter_center (actualUnitarySquare (1 : G))

theorem actualUnitaryIdentityMatrixParameter_smooth :
    ContDiffOn ℝ ∞ (actualUnitaryIdentityMatrixParameter ι) (actualUnitaryIdentityChart ι).target :=
  actualRowChosenMatrixParameter_smooth (actualUnitarySquare (1 : G))

theorem actualUnitaryIdentityMatrixParameter_jet :
    HasFDerivAt (actualUnitaryIdentityMatrixParameter ι) (actualUnitaryMatrixDifferential (1 : G)) 0 := by
  rw [actualUnitaryMatrixDifferential_eq]
  exact actualRowChosenMatrixParameter_jet (actualUnitarySquare (1 : G))

theorem actualRowGaugeSliceParameter_center (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    actualRowGaugeSliceParameter A d 0 = A := by
  let C := actualRowGaugeChart A d
  change C.symm 0 = A
  rw [← actualRowGaugeChart_center A d]
  exact C.left_inv (actualRowGaugeChart_center_source A d)

/-- The true physical value of applying the stock unitary parameter
to the actual local slice parameter. -/
def actualRowActionSlice (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) : Z :=
  actualUnitaryRowMultiply ((actualUnitaryIdentityChart ι).symm p.2) (actualRowGaugeSliceParameter A d p.1)

def actualRowActionSliceDomain (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    Set (ActualRowHorizontal A × N) :=
  actualRowGaugeSliceDomain A d ×ˢ (actualUnitaryIdentityChart ι).target

theorem actualRowActionSliceDomain_open (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    IsOpen (actualRowActionSliceDomain A d) :=
  (actualRowGaugeSliceDomain_open A d).prod (actualUnitaryIdentityChart ι).open_target

theorem actualRowActionSliceDomain_zero (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    0 ∈ actualRowActionSliceDomain A d :=
  ⟨actualRowGaugeSliceDomain_zero A d,actualUnitaryIdentityChart_zero_target⟩

theorem actualRowActionSlice_center (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    actualRowActionSlice A d 0 = A := by
  change actualUnitaryRowMultiply ((actualUnitaryIdentityChart ι).symm 0)
    (actualRowGaugeSliceParameter A d 0) = A
  rw [actualUnitaryIdentityChart_symm_zero,actualRowGaugeSliceParameter_center,actualUnitaryOrbit_one]

/-- Analytic ambient representative on the genuine local parameter
domain. The factors are the actual invariant matrix parameters. -/
def actualRowActionSliceMatrix (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) : R :=
  actualUnitaryIdentityMatrixParameter ι p.2 * (actualRowGaugeSliceParameter A d p.1).val

theorem actualRowActionSliceMatrix_val (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) (hp : p ∈ actualRowActionSliceDomain A d) :
    (actualRowActionSlice A d p).val = actualRowActionSliceMatrix A d p := by
  change ((actualUnitaryIdentityChart ι).symm p.2).val * (actualRowGaugeSliceParameter A d p.1).val =
    actualRowActionSliceMatrix A d p
  rw [actualUnitaryIdentityMatrixParameter_val p.2 hp.2]
  rfl

theorem actualRowActionSliceMatrix_center (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    actualRowActionSliceMatrix A d 0 = A.val := by
  rw [← actualRowActionSliceMatrix_val A d 0 (actualRowActionSliceDomain_zero A d),
    actualRowActionSlice_center]

theorem actualRowActionSliceMatrix_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    ContDiffOn ℝ ∞ (actualRowActionSliceMatrix A d) (actualRowActionSliceDomain A d) := by
  have hu : ContDiffOn ℝ ∞ (fun p : ActualRowHorizontal A × N ↦
      actualUnitaryIdentityMatrixParameter ι p.2) (actualRowActionSliceDomain A d) :=
    (actualUnitaryIdentityMatrixParameter_smooth (ι := ι)).comp
      contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hs : ContDiffOn ℝ ∞ (fun p : ActualRowHorizontal A × N ↦
      (actualRowGaugeSliceParameter A d p.1).val) (actualRowActionSliceDomain A d) :=
    (actualRowGaugeSliceParameter_smooth A d).comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  exact (actualAmbientLeftRowMultiply_smooth (ι := ι) (κ := κ)).comp_contDiffOn (hu.prodMk hs)

omit [DecidableEq ι] in
/-- The actual product S×R→R as a real continuous bilinear map. -/
def actualUnitaryLeftRowBilinear : S →L[ℝ] R →L[ℝ] R := by
  letI : FiniteDimensional ℝ S := by
    change FiniteDimensional ℝ (ι → ι → ℂ)
    infer_instance
  letI : FiniteDimensional ℝ R := by
    change FiniteDimensional ℝ (ι → κ → ℂ)
    infer_instance
  let T (X : S) : R →ₗ[ℝ] R :=
    { toFun := fun Y ↦ X * Y
      map_add' := Matrix.mul_add X
      map_smul' := fun r Y ↦ Matrix.mul_smul X r Y }
  exact ({ toFun := fun X ↦ (T X).toContinuousLinearMap
           map_add' := by
             intro X Y
             apply ContinuousLinearMap.ext
             intro B
             exact Matrix.add_mul X Y B
           map_smul' := by
             intro r X
             apply ContinuousLinearMap.ext
             intro B
             exact Matrix.smul_mul r X B } : S →ₗ[ℝ] (R →L[ℝ] R)).toContinuousLinearMap

/-- Off the transverse zero set too, the chosen actual row chart reads
the real projected ambient displacement proved during its construction. -/
def actualRowChosenReadout (A : Z) : R →L[ℝ] M :=
  (actualRowFixedModelEquiv A.val A.property).toContinuousLinearMap.comp
    (actualRowTangentProject A.val A.property)

theorem actualRowChosenReadout_formula (A B : Z) :
    actualRowChosenFixedChart A B = actualRowChosenReadout A (B.val - A.val) := by
  change actualRowFixedChart (actualRowChooseChart A) B =
    actualRowChosenReadout A (B.val - A.val)
  rw [actualRowFixedChart_apply]
  have e := congrFun (actualRowChooseChart A).formula B.val
  rw [e]
  rfl

theorem actualRowChosenReadout_leftInverse (A : Z) :
    LeftInverse (actualRowChosenReadout A) (actualRowInclusionDifferential A) := by
  intro x
  let F := actualRowFixedModelEquiv A.val A.property
  let v := F.symm x
  rw [actualRowInclusionDifferential_eq]
  change F (actualRowTangentProject A.val A.property v.val) = x
  have h : actualRowTangentProject A.val A.property v.val = v := by
    apply Subtype.ext
    have hv : actualRowGramDerivative A.val v.val = 0 := v.property
    rw [actualRowTangentProject_coe,hv,map_zero,sub_zero]
  rw [h,F.apply_symm_apply]

/-- The physical action times slice has the literal expected differential
after matrix inclusion: unitary generator times A plus horizontal. -/
theorem actualRowActionSliceMatrix_jet (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    HasFDerivAt (actualRowActionSliceMatrix A d)
      ((actualRowInclusionDifferential A).comp (actualRowOrbitSplit A).symm.toContinuousLinearMap) 0 := by
  let H := ActualRowHorizontal A
  let f : H × N → S := fun p ↦ actualUnitaryIdentityMatrixParameter ι p.2
  let g : H × N → R := fun p ↦ (actualRowGaugeSliceParameter A d p.1).val
  let U := actualUnitaryMatrixDifferential (1 : G)
  let I := actualRowInclusionDifferential A
  let Jh := (actualRowOrbitRetraction A).ker.subtypeL
  let P₁ := ContinuousLinearMap.fst ℝ H N
  let P₂ := ContinuousLinearMap.snd ℝ H N
  have hu : HasFDerivAt f (U.comp P₂) 0 :=
    actualUnitaryIdentityMatrixParameter_jet.comp (f := fun p : H × N ↦ p.2)
      (0 : H × N) P₂.hasFDerivAt
  have hs : HasFDerivAt g ((I.comp Jh).comp P₁) 0 :=
    (actualRowGaugeSliceParameter_jet A d).comp (f := fun p : H × N ↦ p.1)
      (0 : H × N) P₁.hasFDerivAt
  let m := actualUnitaryLeftRowBilinear (ι := ι) (κ := κ)
  have hd := m.hasFDerivAt_of_bilinear hu hs
  have hu0 : f 0 = 1 := actualUnitaryIdentityMatrixParameter_center
  have hg0 : g 0 = A.val := congrArg Subtype.val (actualRowGaugeSliceParameter_center A d)
  let D := m.precompR (H × N) (f 0) ((I.comp Jh).comp P₁) +
    m.precompL (H × N) (U.comp P₂) (g 0)
  change HasFDerivAt (actualRowActionSliceMatrix A d) D 0 at hd
  have hD : D = I.comp (actualRowOrbitSplit A).symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    change f 0 * I p.1.val + U p.2 * g 0 = I ((actualRowOrbitSplit A).symm p)
    rw [hu0,hg0,Matrix.one_mul,actualRowOrbitSplit_symm_apply,map_add,
      actualUnitaryOrbitDerivative_coordinate,actualUnitaryIdentitySkewEquiv_val]
  exact hD ▸ hd

/-- The literal action×slice map in the actual chart, expressed through
the proven linear readout on physical matrices. -/
def actualRowActionSliceCoordinates (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) : M :=
  actualRowChosenReadout A (actualRowActionSliceMatrix A d p - A.val)

theorem actualRowActionSliceCoordinates_formula (A : Z) (d : ActualRowGaugeCoordinateChart A)
    (p : ActualRowHorizontal A × N) (hp : p ∈ actualRowActionSliceDomain A d) :
    actualRowActionSliceCoordinates A d p = actualRowChosenFixedChart A (actualRowActionSlice A d p) := by
  rw [actualRowChosenReadout_formula,actualRowActionSliceMatrix_val A d p hp]
  rfl

theorem actualRowActionSliceCoordinates_center (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    actualRowActionSliceCoordinates A d 0 = 0 := by
  rw [actualRowActionSliceCoordinates_formula A d 0 (actualRowActionSliceDomain_zero A d),
    actualRowActionSlice_center,actualRowChosenFixedChart_center]

theorem actualRowActionSliceCoordinates_smooth (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    ContDiffOn ℝ ∞ (actualRowActionSliceCoordinates A d) (actualRowActionSliceDomain A d) :=
  (actualRowChosenReadout A).contDiff.comp_contDiffOn
    ((actualRowActionSliceMatrix_smooth A d).sub contDiffOn_const)

/-- The genuine native chosen-chart derivative is exactly the inverse
of the already verified action-horizontal block split. -/
theorem actualRowActionSliceCoordinates_jet (A : Z) (d : ActualRowGaugeCoordinateChart A) :
    HasFDerivAt (actualRowActionSliceCoordinates A d)
      (actualRowOrbitSplit A).symm.toContinuousLinearMap 0 := by
  have h := (actualRowChosenReadout A).hasFDerivAt.comp 0
    ((actualRowActionSliceMatrix_jet A d).sub_const A.val)
  have hD : (actualRowChosenReadout A).comp ((actualRowInclusionDifferential A).comp
      (actualRowOrbitSplit A).symm.toContinuousLinearMap) =
      (actualRowOrbitSplit A).symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    exact actualRowChosenReadout_leftInverse A ((actualRowOrbitSplit A).symm p)
  rw [hD] at h
  exact h

#print axioms actualUnitaryIdentityMatrixParameter_jet
#print axioms actualRowActionSliceMatrix_val
#print axioms actualRowActionSliceMatrix_smooth
#print axioms actualRowChosenReadout_leftInverse
#print axioms actualRowActionSliceMatrix_jet
#print axioms actualRowActionSliceCoordinates_formula
#print axioms actualRowActionSliceCoordinates_jet
end CannasHarness.Smooth.HW20ActualRowActionSliceJet
