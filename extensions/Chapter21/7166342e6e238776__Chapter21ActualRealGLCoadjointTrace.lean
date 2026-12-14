import CannasHarness.Chapter21ActualRealGLLieGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Cannas §21.5 p139 b003–b005: the actual real GL(n) conjugation
differential and coadjoint action on its continuous dual. The trace
identification uses the full real matrix algebra, not the compact or
skew-symmetric model. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Function Matrix Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualRealGLCoadjointTrace
open CannasHarness.Chapter21ActualRealMatrixAdjoint
open CannasHarness.Chapter21ActualRealGLLieGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
local notation "IG" => 𝓘(ℝ,M)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

private theorem exactGLExtChart (g : G) :
    extChartAt IG g = (glChart (ι := ι)).toPartialEquiv := by
  simp only [extChartAt,nativeGL_chartAt,OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]

theorem literalGLInclusion_hasMFDerivAt (g : G) :
    HasMFDerivAt IG IG (fun u : G => (u : M)) g (ContinuousLinearMap.id ℝ M) := by
  refine ⟨nativeGL_smooth_inclusion.continuous.continuousAt,?_⟩
  let e := glChart (ι := ι)
  have ht : (g : M) ∈ e.target := by
    rw [← glChart_apply g]
    exact e.map_source (by rw [glChart_source]; exact mem_univ g)
  have h : (fun z : M => (e.symm z : M)) =ᶠ[𝓝 (g : M)] id := by
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    change (e.symm z : M) = z
    exact e.right_inv hz
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,writtenInExtChartAt,
    exactGLExtChart,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp]
  exact (hasFDerivAt_id (g : M)).congr_of_eventuallyEq h

def literalGLConjugation (g h : G) : G := g * h * g⁻¹

private theorem literalGLConjugation_smooth (g : G) :
    ContMDiff IG IG ∞ (literalGLConjugation g) := by
  have h : ContMDiff IG IG ∞ (fun u : G => g * u) :=
    nativeGL_smooth_mul.comp (contMDiff_const.prodMk contMDiff_id)
  exact nativeGL_smooth_mul.comp (h.prodMk contMDiff_const)

/-- The actual native manifold derivative, not an assigned linear operator. -/
def literalGLAdjoint (g : G) : M →L[ℝ] M :=
  mfderiv IG IG (literalGLConjugation g) 1

theorem literalGLAdjoint_eq_matrix (g : G) (Y : M) :
    literalGLAdjoint g Y = (g : M) * Y * (g⁻¹ : G).val := by
  let f := literalGLConjugation g
  let i : G → M := fun u => ↑u
  let L := glAdjointLinear g
  have hf : MDifferentiableAt IG IG f (1 : G) :=
    (literalGLConjugation_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hL : ContMDiff IG IG ∞ (L : M → M) := L.contDiff.contMDiff
  have h₁ := mfderiv_comp_apply (f := f) (g := i) (1 : G)
    (literalGLInclusion_hasMFDerivAt (f 1)).mdifferentiableAt hf Y
  have h₂ := mfderiv_comp_apply (f := i) (g := (L : M → M)) (1 : G)
    (hL.contMDiffAt.mdifferentiableAt (by simp))
    (literalGLInclusion_hasMFDerivAt (1 : G)).mdifferentiableAt Y
  have he : i ∘ f = (L : M → M) ∘ i := rfl
  rw [he] at h₁
  have h := h₁.symm.trans h₂
  change mfderiv IG IG (fun u : G => (u : M)) (f 1) (literalGLAdjoint g Y) =
    mfderiv IG IG (L : M → M) (i 1) (mfderiv IG IG (fun u : G => (u : M)) 1 Y) at h
  rw [(literalGLInclusion_hasMFDerivAt (f 1)).mfderiv,
    (literalGLInclusion_hasMFDerivAt (1 : G)).mfderiv,mfderiv_eq_fderiv,L.fderiv] at h
  exact h

/-- The actual coadjoint linear operator precomposes with the derivative
of inverse group conjugation, with the book's inverse convention. -/
def literalGLCoadjoint (g : G) : D →L[ℝ] D :=
  (ContinuousLinearMap.compL ℝ M M ℝ).flip (literalGLAdjoint g⁻¹)

theorem literalGLCoadjoint_eval (g : G) (ξ : D) (Y : M) :
    literalGLCoadjoint g ξ Y = ξ ((g⁻¹ : G).val * Y * (g : M)) := by
  change ξ (literalGLAdjoint g⁻¹ Y) = _
  rw [literalGLAdjoint_eq_matrix,inv_inv]

def matrixTraceCovector (A : M) : D :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ M A)

theorem matrixTraceCovector_eval (A B : M) :
    matrixTraceCovector A B = Matrix.trace (A * B) :=
  rfl

/-- The literal inverse reads the opposite-index actual matrix units. -/
def matrixOfTraceCovector (ξ : D) : M :=
  Matrix.of fun i j => ξ (Matrix.single j i 1)

theorem matrixOfTraceCovector_trace (A : M) :
    matrixOfTraceCovector (matrixTraceCovector A) = A := by
  apply Matrix.ext
  intro i j
  change Matrix.trace (A * Matrix.single j i (1 : ℝ)) = A i j
  simp [Matrix.trace_mul_single]

theorem traceCovector_matrixOf (ξ : D) :
    matrixTraceCovector (matrixOfTraceCovector ξ) = ξ := by
  ext B
  refine Matrix.induction_on' B ?_ ?_ ?_
  · simp
  · intro P Q hp hq
    simp only [map_add,hp,hq]
  · intro i j c
    have e : (Matrix.single i j c : M) = c • Matrix.single i j 1 := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul]
    congr 1
    change Matrix.trace (matrixOfTraceCovector ξ * Matrix.single i j (1 : ℝ)) =
      ξ (Matrix.single i j 1)
    simp [Matrix.trace_mul_single,matrixOfTraceCovector]

/-- Nondegenerate trace pairing, explicitly inverted on the actual
continuous dual, for every finite rank including the empty index. -/
def actualGLTraceDual : M ≃L[ℝ] D where
  toLinearEquiv :=
    { toFun := matrixTraceCovector
      invFun := matrixOfTraceCovector
      left_inv := matrixOfTraceCovector_trace
      right_inv := traceCovector_matrixOf
      map_add' := by
        intro A B
        ext Y
        change Matrix.trace ((A+B)*Y) = Matrix.trace (A*Y) + Matrix.trace (B*Y)
        rw [add_mul,Matrix.trace_add]
      map_smul' := by
        intro a A
        ext Y
        change Matrix.trace ((a • A)*Y) = a • Matrix.trace (A*Y)
        rw [smul_mul_assoc,Matrix.trace_smul] }
  continuous_toFun := by
    change Continuous (fun A : M =>
      (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.comp
        (ContinuousLinearMap.mul ℝ M A))
    exact (ContinuousLinearMap.compL ℝ M M ℝ
      (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap).continuous.comp
      (ContinuousLinearMap.mul ℝ M).continuous
  continuous_invFun := by
    apply continuous_matrix
    intro i j
    change Continuous (fun ξ : D => ξ (Matrix.single j i 1))
    exact (ContinuousLinearMap.apply ℝ ℝ (Matrix.single j i (1 : ℝ))).continuous

theorem actualGLTraceDual_apply (A B : M) :
    actualGLTraceDual A B = Matrix.trace (A*B) := rfl

theorem actualGLTraceDual_inverse_apply (ξ : D) (i j : ι) :
    actualGLTraceDual.symm ξ i j = ξ (Matrix.single j i 1) := rfl

/-- Coadjoint transport on the full continuous dual is literal matrix
conjugation when expressed through the genuine trace isomorphism. -/
theorem actualGLCoadjoint_trace_transport (g : G) (A : M) :
    literalGLCoadjoint g (actualGLTraceDual A) =
      actualGLTraceDual (literalGLAdjoint g A) := by
  ext Y
  rw [literalGLCoadjoint_eval,actualGLTraceDual_apply,actualGLTraceDual_apply,
    literalGLAdjoint_eq_matrix]
  calc
    Matrix.trace (A * ((g⁻¹ : G).val * Y * (g : M))) =
        Matrix.trace ((A * (g⁻¹ : G).val * Y) * (g : M)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((g : M) * (A * (g⁻¹ : G).val * Y)) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

#print axioms literalGLInclusion_hasMFDerivAt
#print axioms literalGLAdjoint_eq_matrix
#print axioms literalGLCoadjoint_eval
#print axioms matrixOfTraceCovector_trace
#print axioms traceCovector_matrixOf
#print axioms actualGLTraceDual
#print axioms actualGLTraceDual_inverse_apply
#print axioms actualGLCoadjoint_trace_transport
end CannasHarness.Chapter21ActualRealGLCoadjointTrace
