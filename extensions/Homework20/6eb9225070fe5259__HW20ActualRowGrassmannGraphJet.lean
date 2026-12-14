import CannasHarness.HW20ActualRowGrassmannGraph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The actual rectangular graph readout, C∞ on its actual determinant
open, and its first derivative on the true native row level at the
physical center. This is not an inverse graph-chart assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

noncomputable section
open Function Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphJet

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IR" => (𝓘(ℝ,R))
local notation "IW" => (𝓘(ℝ,W))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

omit [DecidableEq ι] in
private def rightTriangle {σ : Type*} [Fintype σ] (P : Matrix κ σ ℂ) :
    R →L[ℝ] Matrix ι σ ℂ := by
  letI : FiniteDimensional ℝ R := by
    change FiniteDimensional ℝ (ι → κ → ℂ)
    infer_instance
  exact ({ toFun := fun X ↦ X * P
           map_add' := fun U V ↦ Matrix.add_mul U V P
           map_smul' := fun t X ↦ Matrix.smul_mul t X P } :
      R →ₗ[ℝ] Matrix ι σ ℂ).toContinuousLinearMap

def actualRowGraphPivot (A : Z) : R →L[ℝ] S :=
  rightTriangle A.valᴴ

def actualRowGraphLinearReadout (A : Z) : R →L[ℝ] W :=
  rightTriangle (actualRowComplementColumns A)

theorem actualRowGraphPivot_apply (A : Z) (B : R) :
    actualRowGraphPivot A B = B * A.valᴴ := rfl

theorem actualRowGraphLinearReadout_apply (A : Z) (B : R) :
    actualRowGraphLinearReadout A B = B * actualRowComplementColumns A := rfl

/-- Literal ambient graph expression of which the original row
readout is the restriction. -/
def actualRowGraphAmbient (A : Z) (B : R) : W :=
  (actualRowGraphPivot A B)⁻¹ * actualRowGraphLinearReadout A B

theorem actualRowGraphAmbient_row (A B : Z) :
    actualRowGraphAmbient A B.val = actualRowGraphParameter A B := rfl

private theorem determinant_smooth_of_entries {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → S}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x ↦ f x i j)) :
    ContDiff ℝ ∞ (fun x ↦ (f x).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ ↦ h (σ i) i)

private theorem matrix_determinant_smooth :
    ContDiff ℝ ∞ (Matrix.det : S → ℂ) :=
  determinant_smooth_of_entries (f := id) (fun i j ↦ contDiff_apply_apply ℝ ℂ i j)

private theorem matrix_adjugate_smooth :
    ContDiff ℝ ∞ (Matrix.adjugate : S → S) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply determinant_smooth_of_entries
  intro a b
  simp_rw [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply_apply ℝ ℂ a b

private theorem matrix_inverse_smoothAt (T : S) (hT : T.det ≠ 0) :
    ContDiffAt ℝ ∞ (Inv.inv : S → S) T := by
  have he : (Inv.inv : S → S) = fun X ↦ X.det⁻¹ • X.adjugate := by
    funext X
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [he]
  exact (matrix_determinant_smooth.contDiffAt.inv hT).smul matrix_adjugate_smooth.contDiffAt

theorem actualRowGraphAmbient_smoothAt (A : Z) (B : R)
    (hB : (actualRowGraphPivot A B).det ≠ 0) :
    ContDiffAt ℝ ∞ (actualRowGraphAmbient A) B := by
  let L : S →L[ℝ] W →L[ℝ] W := actualUnitaryLeftRowBilinear
  have hInv : ContDiffAt ℝ ∞ (fun X : R ↦ (actualRowGraphPivot A X)⁻¹) B :=
    (matrix_inverse_smoothAt _ hB).comp B (actualRowGraphPivot A).contDiff.contDiffAt
  have hL := L.contDiff.contDiffAt.comp B hInv
  exact hL.clm_apply (actualRowGraphLinearReadout A).contDiff.contDiffAt

/-- The real first derivative of the actual graph readout at its
physical center is exactly H ↦ HJ. The other product term vanishes
since AJ=0, and no graph inverse has been assumed. -/
theorem actualRowGraphAmbient_jet (A : Z) :
    HasFDerivAt (actualRowGraphAmbient A) (actualRowGraphLinearReadout A) A.val := by
  let P := actualRowGraphPivot A
  let H := actualRowGraphLinearReadout A
  let L : S →L[ℝ] W →L[ℝ] W := actualUnitaryLeftRowBilinear
  let f : R → W →L[ℝ] W := fun X ↦ L ((P X)⁻¹)
  have hP : P A.val = 1 := A.property
  have hH : H A.val = 0 := actualRowComplementColumns_annihilated A
  have hdet : (P A.val).det ≠ 0 := by rw [hP,Matrix.det_one]; exact one_ne_zero
  have hi : ContDiffAt ℝ ∞ (fun X : R ↦ (P X)⁻¹) A.val :=
    (matrix_inverse_smoothAt _ hdet).comp A.val P.contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ f A.val := L.contDiff.contDiffAt.comp A.val hi
  have hfj : HasFDerivAt f (fderiv ℝ f A.val) A.val :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hf0 : f A.val = ContinuousLinearMap.id ℝ W := by
    apply ContinuousLinearMap.ext
    intro X
    change (P A.val)⁻¹ * X = X
    rw [hP,inv_one,Matrix.one_mul]
  have h := hfj.clm_apply H.hasFDerivAt
  have he : (f A.val).comp H + (fderiv ℝ f A.val).flip (H A.val) = H := by
    apply ContinuousLinearMap.ext
    intro X
    change f A.val (H X) + fderiv ℝ f A.val X (H A.val) = H X
    rw [hf0,hH,map_zero,add_zero]
    rfl
  rw [he] at h
  exact h

theorem actualRowGraphParameter_native_smoothAt (A B : Z) (hB : B ∈ actualRowGraphWindow A) :
    ContMDiffAt IM IW ∞ (actualRowGraphParameter A : Z → W) B :=
  (actualRowGraphAmbient_smoothAt A B.val hB).contMDiffAt.comp B
    (actualRowLevel_inclusion_smooth ι κ B)

theorem actualRowGraphParameter_native_jet (A : Z) :
    HasMFDerivAt IM IW (actualRowGraphParameter A : Z → W) A
      ((actualRowGraphLinearReadout A).comp (actualRowInclusionDifferential A)) := by
  have hi : HasMFDerivAt IM IR (Subtype.val : Z → R) A (actualRowInclusionDifferential A) :=
    (actualRowInclusion_hasMFDerivAt A).mdifferentiableAt.hasMFDerivAt
  exact (actualRowGraphAmbient_jet A).hasMFDerivAt.comp A hi

#print axioms actualRowGraphPivot_apply
#print axioms actualRowGraphLinearReadout_apply
#print axioms actualRowGraphAmbient_row
#print axioms actualRowGraphAmbient_smoothAt
#print axioms actualRowGraphAmbient_jet
#print axioms actualRowGraphParameter_native_smoothAt
#print axioms actualRowGraphParameter_native_jet
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphJet
