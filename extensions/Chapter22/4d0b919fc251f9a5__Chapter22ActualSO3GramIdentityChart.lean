import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Cannas da Silva §22.4 PDF145 b002. Actual local real-matrix
geometry of SO(3) via Gram coordinates; the chart is on the
original SO(3) subtype, not an unrelated Euclidean parameter family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Topology
namespace CannasHarness.Chapter22ActualSO3GramIdentityChart

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Actual real transpose on the ambient matrix normed space. -/
def transposeCLM : Mat →L[ℝ] Mat :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap

@[simp] theorem transposeCLM_apply (A : Mat) : transposeCLM A = Aᵀ := rfl

def symmetricCLM : Mat →L[ℝ] Mat := (1/2 : ℝ) • (transposeCLM + ContinuousLinearMap.id ℝ Mat)
def skewProjectionAmbient : Mat →L[ℝ] Mat := ContinuousLinearMap.id ℝ Mat - symmetricCLM
def skewModel : Submodule ℝ Mat := symmetricCLM.ker
abbrev Skew := ↥skewModel

@[simp] theorem symmetricCLM_apply (A : Mat) : symmetricCLM A = (1/2 : ℝ) • (Aᵀ+A) := rfl
@[simp] theorem skewProjectionAmbient_apply (A : Mat) : skewProjectionAmbient A = A-symmetricCLM A := rfl

theorem skewModel_mem_iff (A : Mat) : A ∈ skewModel ↔ Aᵀ = -A := by
  rw [show A ∈ skewModel ↔ symmetricCLM A = 0 by rfl, symmetricCLM_apply]
  rw [smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0)]
  exact eq_neg_iff_add_eq_zero.symm

private theorem symmetricCLM_is_symmetric (A : Mat) : (symmetricCLM A)ᵀ = symmetricCLM A := by
  simp only [symmetricCLM_apply,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose]
  rw [add_comm]

private theorem symmetricCLM_fixes {A : Mat} (hA : Aᵀ = A) : symmetricCLM A = A := by
  rw [symmetricCLM_apply,hA,← two_smul ℝ A,smul_smul]
  norm_num

theorem skewProjectionAmbient_mem (A : Mat) : skewProjectionAmbient A ∈ skewModel := by
  change symmetricCLM (A-symmetricCLM A) = 0
  rw [map_sub,symmetricCLM_fixes (symmetricCLM_is_symmetric A),sub_self]

theorem skewProjectionAmbient_fixes {A : Mat} (h : A ∈ skewModel) : skewProjectionAmbient A = A := by
  change A-symmetricCLM A = A
  have h' : symmetricCLM A = 0 := h
  rw [h',sub_zero]

def skewProjection : Mat →L[ℝ] Skew :=
  skewProjectionAmbient.codRestrict skewModel skewProjectionAmbient_mem

/-- Actual normalized nonlinear level function, not an abstract cut. -/
def gramDefect (A : Mat) : Mat := (1/2 : ℝ) • (Aᵀ*A-1)

theorem gramDefect_is_symmetric (A : Mat) : (gramDefect A)ᵀ = gramDefect A := by
  simp [gramDefect,Matrix.transpose_mul]

theorem gramDefect_zero_iff (A : Mat) : gramDefect A = 0 ↔ A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [gramDefect,smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0),
    sub_eq_zero,mem_orthogonalGroup_iff']

theorem gramDefect_contDiff : ContDiff ℝ ∞ gramDefect := by
  have hA : ContDiff ℝ ∞ (fun A : Mat ↦ Aᵀ) := transposeCLM.contDiff
  exact ((hA.mul contDiff_id).sub contDiff_const).const_smul (1/2 : ℝ)

/-- Native ambient derivative of the actual normalized Gram function. -/
def gramDerivative (A : Mat) : Mat →L[ℝ] Mat :=
  (1/2 : ℝ) • (Aᵀ • ContinuousLinearMap.id ℝ Mat + MulOpposite.op A • transposeCLM)

theorem gramDerivative_apply (A V : Mat) :
    gramDerivative A V = (1/2 : ℝ) • (Aᵀ*V+Vᵀ*A) := rfl

theorem gramDefect_hasFDerivAt (A : Mat) : HasFDerivAt gramDefect (gramDerivative A) A := by
  have h := (transposeCLM.hasFDerivAt (x := A)).mul'
    ((ContinuousLinearMap.id ℝ Mat).hasFDerivAt (x := A))
  exact (h.sub_const (1 : Mat)).const_smul (1/2 : ℝ)

theorem gramDerivative_one : gramDerivative 1 = symmetricCLM := by
  ext V
  rw [gramDerivative_apply,symmetricCLM_apply,transpose_one,one_mul,mul_one,add_comm]

theorem gramDerivative_kernel_at_rotation (g : SO3) (V : Mat) :
    gramDerivative g.val V = 0 ↔ g.valᵀ*V ∈ skewModel := by
  rw [gramDerivative_apply,skewModel_mem_iff,transpose_mul,transpose_transpose,
    smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0)]
  rw [add_comm]
  exact eq_neg_iff_add_eq_zero.symm

/-- Exact normal right inverse on the symmetric directions, at every
point of the actual SO(3) matrix group. -/
theorem gramDerivative_hits_symmetric_at_rotation (g : SO3) (S : Mat) (hS : Sᵀ = S) :
    gramDerivative g.val (g.val*S) = S := by
  have hG : g.valᵀ*g.val = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.property).1
  rw [gramDerivative_apply,Matrix.transpose_mul,hS,← mul_assoc,hG,one_mul,
    mul_assoc,hG,mul_one,← two_smul ℝ S,smul_smul]
  norm_num

/-- Local Gram normal coordinates: retain only the skew part of A−1,
and put the genuine Gram defect into the symmetric slot. -/
def gramPhi (A : Mat) : Mat := skewProjectionAmbient (A-1)+gramDefect A

@[simp] theorem gramPhi_one : gramPhi (1:Mat) = 0 := by
  simp [gramPhi,gramDefect]

theorem gramPhi_contDiff : ContDiff ℝ ∞ gramPhi :=
  (skewProjectionAmbient.contDiff.comp (contDiff_id.sub contDiff_const)).add gramDefect_contDiff

theorem gramPhi_mem_skew_iff_orthogonal (A : Mat) :
    gramPhi A ∈ skewModel ↔ A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  change symmetricCLM (skewProjectionAmbient (A-1)+gramDefect A) = 0 ↔ _
  have hz : symmetricCLM (skewProjectionAmbient (A-1)) = 0 :=
    skewProjectionAmbient_mem (A-1)
  rw [map_add,hz,zero_add,symmetricCLM_fixes (gramDefect_is_symmetric A),gramDefect_zero_iff]

theorem gramPhi_hasFDerivAt_one :
    HasFDerivAt gramPhi (ContinuousLinearMap.id ℝ Mat) (1 : Mat) := by
  have hs : HasFDerivAt (fun A : Mat ↦ skewProjectionAmbient (A-1)) skewProjectionAmbient (1:Mat) :=
    (skewProjectionAmbient.hasFDerivAt.comp (1:Mat)
      ((ContinuousLinearMap.id ℝ Mat).hasFDerivAt.sub_const 1)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  refine (hs.add (gramDefect_hasFDerivAt 1)).congr_fderiv ?_
  rw [gramDerivative_one,skewProjectionAmbient, sub_add_cancel]

private theorem matrixDet_continuous : Continuous (fun A : Mat ↦ A.det) := by
  rw [show (fun A : Mat ↦ A.det) = (fun A : Mat ↦
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) by
    funext A
    rw [Matrix.det_fin_three]
    ring]
  have h (i j : Fin 3) : Continuous (fun A : Mat ↦ A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (((h 0 0).mul (((h 1 1).mul (h 2 2)).sub ((h 1 2).mul (h 2 1)))).sub
    ((h 0 1).mul (((h 1 0).mul (h 2 2)).sub ((h 1 2).mul (h 2 0))))).add
    ((h 0 2).mul (((h 1 0).mul (h 2 1)).sub ((h 1 1).mul (h 2 0))))

/-- Over the real orthogonal locus the positive determinant open cut
is precisely determinant one. This is what makes the chart land in SO(3),
rather than silently charting all matrices or the orientation-reversing part. -/
theorem orthogonal_pos_det_mem_SO3 {A : Mat}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hpos : 0 < A.det) :
    A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine mem_specialOrthogonalGroup_iff.mpr ⟨hA,?_⟩
  have hG := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hsq : A.det*A.det = 1 := by
    simpa only [det_mul,det_transpose,det_one] using congrArg Matrix.det hG
  have hz : (A.det-1)*(A.det+1) = 0 := by nlinarith
  have hp : A.det+1 ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp)

/-- The genuine ambient smooth inverse-function chart near I. -/
def gramAmbientChart : OpenPartialHomeomorph Mat Mat :=
  gramPhi_contDiff.contDiffAt.toOpenPartialHomeomorph gramPhi
    (f' := ContinuousLinearEquiv.refl ℝ Mat) gramPhi_hasFDerivAt_one (by simp)

@[simp] theorem gramAmbientChart_apply (A : Mat) : gramAmbientChart A = gramPhi A := rfl

private theorem ambient_one_mem : (1:Mat) ∈ gramAmbientChart.source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ Mat) gramPhi_contDiff.contDiffAt
    gramPhi_hasFDerivAt_one (by simp)

private theorem ambient_zero_mem : (0:Mat) ∈ gramAmbientChart.target := by
  simpa only [gramAmbientChart_apply,gramPhi_one] using gramAmbientChart.map_source ambient_one_mem

private theorem ambient_symm_zero : gramAmbientChart.symm (0:Mat) = 1 := by
  simpa only [gramAmbientChart_apply,gramPhi_one] using gramAmbientChart.left_inv ambient_one_mem

def gramRegular : Set Mat :=
  fderiv ℝ gramPhi ⁻¹' Set.range ((↑) : (Mat ≃L[ℝ] Mat) → (Mat →L[ℝ] Mat))

private theorem gramRegular_open : IsOpen gramRegular :=
  ContinuousLinearEquiv.isOpen.preimage (gramPhi_contDiff.continuous_fderiv (by simp))

private theorem gramRegular_one : (1:Mat) ∈ gramRegular := by
  refine ⟨ContinuousLinearEquiv.refl ℝ Mat,?_⟩
  exact gramPhi_hasFDerivAt_one.fderiv.symm

def ambientPositiveSource : Set Mat :=
  gramAmbientChart.source ∩ (gramRegular ∩ {A : Mat | 0 < A.det})

def ambientPositiveTarget : Set Mat :=
  gramAmbientChart.target ∩ gramAmbientChart.symm ⁻¹' ambientPositiveSource

private theorem ambientPositiveSource_open : IsOpen ambientPositiveSource :=
  gramAmbientChart.open_source.inter (gramRegular_open.inter
    (isOpen_lt continuous_const matrixDet_continuous))

private theorem ambientPositiveTarget_open : IsOpen ambientPositiveTarget :=
  gramAmbientChart.isOpen_inter_preimage_symm ambientPositiveSource_open

private theorem ambientPositiveSource_one : (1:Mat) ∈ ambientPositiveSource :=
  ⟨ambient_one_mem,gramRegular_one, by simp⟩

private theorem ambientPositiveTarget_zero : (0:Mat) ∈ ambientPositiveTarget := by
  refine ⟨ambient_zero_mem,?_⟩
  change gramAmbientChart.symm (0:Mat) ∈ ambientPositiveSource
  rw [ambient_symm_zero]
  exact ambientPositiveSource_one

private theorem ambient_mapped_into_target {A : Mat} (hA : A ∈ ambientPositiveSource) :
    gramPhi A ∈ ambientPositiveTarget := by
  rw [← gramAmbientChart_apply]
  refine ⟨gramAmbientChart.map_source hA.1,?_⟩
  change gramAmbientChart.symm (gramAmbientChart A) ∈ ambientPositiveSource
  rw [gramAmbientChart.left_inv hA.1]
  exact hA

private theorem ambient_inverse_left {A : Mat} (hA : A ∈ ambientPositiveSource) :
    gramAmbientChart.symm (gramPhi A) = A :=
  gramAmbientChart.left_inv hA.1

private theorem ambient_inverse_right {X : Mat} (hX : X ∈ ambientPositiveTarget) :
    gramPhi (gramAmbientChart.symm X) = X :=
  gramAmbientChart.right_inv hX.1

private theorem ambientInverse_smooth : ContDiffOn ℝ ∞ gramAmbientChart.symm ambientPositiveTarget := by
  intro X hX
  obtain ⟨e,he⟩ := hX.2.2.1
  have hΦ : ContDiffAt ℝ ∞ gramPhi (gramAmbientChart.symm X) :=
    gramPhi_contDiff.contDiffAt
  have hD : HasFDerivAt gramPhi (e : Mat →L[ℝ] Mat) (gramAmbientChart.symm X) := by
    rw [he]
    exact (hΦ.differentiableAt (by simp)).hasFDerivAt
  exact (gramAmbientChart.contDiffAt_symm (f₀' := e) (a := X) hX.1 hD hΦ).contDiffWithinAt

private theorem ambientInverse_hasFDerivAt_zero :
    HasFDerivAt gramAmbientChart.symm (ContinuousLinearMap.id ℝ Mat) (0:Mat) := by
  have hD : HasFDerivAt gramAmbientChart ((ContinuousLinearEquiv.refl ℝ Mat) : Mat →L[ℝ] Mat)
      (gramAmbientChart.symm (0:Mat)) := by
    rw [ambient_symm_zero]
    exact gramPhi_hasFDerivAt_one
  exact gramAmbientChart.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ Mat)
    (a := (0:Mat)) ambient_zero_mem hD

def identityGroupSource : Set SO3 := Subtype.val ⁻¹' ambientPositiveSource
def identityModelTarget : Set Skew := Subtype.val ⁻¹' ambientPositiveTarget

def nativeForwardExtension (A : Mat) : Skew := skewProjection (gramPhi A)

theorem nativeForwardExtension_smooth : ContDiff ℝ ∞ nativeForwardExtension :=
  skewProjection.contDiff.comp gramPhi_contDiff

def groupToSkew (g : SO3) : Skew := nativeForwardExtension g.val

def skewToGroup (X : Skew) : SO3 := by
  classical
  by_cases h : X ∈ identityModelTarget
  · let A := gramAmbientChart.symm X.val
    have hΦ : gramPhi A = X.val := ambient_inverse_right h
    have ho : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [← gramPhi_mem_skew_iff_orthogonal,hΦ]
      exact X.property
    exact ⟨A, orthogonal_pos_det_mem_SO3 ho h.2.2.2⟩
  · exact 1

theorem groupToSkew_val (g : SO3) : (groupToSkew g).val = gramPhi g.val :=
  skewProjectionAmbient_fixes ((gramPhi_mem_skew_iff_orthogonal _).mpr
    (mem_specialOrthogonalGroup_iff.mp g.property).1)

theorem skewToGroup_val (X : Skew) (hX : X ∈ identityModelTarget) :
    (skewToGroup X).val = gramAmbientChart.symm X.val := by
  simp only [skewToGroup,dif_pos hX]

private theorem identityForward_maps : MapsTo groupToSkew identityGroupSource identityModelTarget := by
  intro g hg
  change (groupToSkew g).val ∈ ambientPositiveTarget
  rw [groupToSkew_val]
  exact ambient_mapped_into_target hg

private theorem identityInverse_maps : MapsTo skewToGroup identityModelTarget identityGroupSource := by
  intro X hX
  change (skewToGroup X).val ∈ ambientPositiveSource
  rw [skewToGroup_val X hX]
  exact hX.2

private theorem identityInverse_val_contDiffOn :
    ContDiffOn ℝ ∞ (fun X : Skew ↦ (skewToGroup X).val) identityModelTarget := by
  have h : ContDiffOn ℝ ∞ (fun X : Skew ↦ gramAmbientChart.symm X.val) identityModelTarget :=
    ambientInverse_smooth.comp skewModel.subtypeL.contDiff.contDiffOn (fun _ hX ↦ hX)
  exact h.congr skewToGroup_val

/-- A true chart on the original real SO(3) subset, with its inherited
matrix topology and a genuine open skew-matrix target. -/
def actualSO3IdentityGramChart : OpenPartialHomeomorph SO3 Skew where
  toPartialEquiv :=
    { toFun := groupToSkew
      invFun := skewToGroup
      source := identityGroupSource
      target := identityModelTarget
      map_source' := identityForward_maps
      map_target' := identityInverse_maps
      left_inv' := by
        intro g hg
        apply Subtype.ext
        rw [skewToGroup_val _ (identityForward_maps hg),groupToSkew_val]
        exact ambient_inverse_left hg
      right_inv' := by
        intro X hX
        apply Subtype.ext
        rw [groupToSkew_val,skewToGroup_val _ hX]
        exact ambient_inverse_right hX }
  open_source := ambientPositiveSource_open.preimage continuous_subtype_val
  open_target := ambientPositiveTarget_open.preimage continuous_subtype_val
  continuousOn_toFun :=
    (nativeForwardExtension_smooth.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr identityInverse_val_contDiffOn.continuousOn

theorem actualSO3IdentityGramChart_at_one :
    (1:SO3) ∈ actualSO3IdentityGramChart.source ∧ actualSO3IdentityGramChart (1:SO3) = 0 := by
  refine ⟨ambientPositiveSource_one,?_⟩
  apply Subtype.ext
  exact (groupToSkew_val 1).trans gramPhi_one

theorem actualSO3IdentityGramChart_inverse_at_zero :
    (0:Skew) ∈ actualSO3IdentityGramChart.target ∧ actualSO3IdentityGramChart.symm (0:Skew) = 1 := by
  refine ⟨ambientPositiveTarget_zero,?_⟩
  apply Subtype.ext
  exact (skewToGroup_val 0 ambientPositiveTarget_zero).trans ambient_symm_zero

theorem actualSO3IdentityGramChart_inverse_smooth :
    ContDiffOn ℝ ∞ (fun X : Skew ↦ (actualSO3IdentityGramChart.symm X).val)
      actualSO3IdentityGramChart.target :=
  identityInverse_val_contDiffOn

/-- The derivative in the genuinely embedded ambient matrix space is
the actual inclusion of the real skew model, with no missing direction
hidden in an abstract tangent map. -/
theorem actualSO3IdentityGramChart_inverse_hasFDerivAt_zero :
    HasFDerivAt (fun X : Skew ↦ (actualSO3IdentityGramChart.symm X).val)
      skewModel.subtypeL (0:Skew) := by
  have h₁ : HasFDerivAt (fun X : Skew ↦ X.val) skewModel.subtypeL (0:Skew) :=
    skewModel.subtypeL.hasFDerivAt
  have h₂ : HasFDerivAt gramAmbientChart.symm (ContinuousLinearMap.id ℝ Mat) ((0:Skew).val) :=
    ambientInverse_hasFDerivAt_zero
  have h := (h₂.comp (0:Skew) h₁).congr_fderiv (ContinuousLinearMap.id_comp _)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [actualSO3IdentityGramChart.open_target.mem_nhds
    actualSO3IdentityGramChart_inverse_at_zero.1] with X hX
  exact skewToGroup_val X hX

#print axioms gramDefect_hasFDerivAt
#print axioms gramDerivative_kernel_at_rotation
#print axioms gramDerivative_hits_symmetric_at_rotation
#print axioms gramPhi_hasFDerivAt_one
#print axioms orthogonal_pos_det_mem_SO3
#print axioms actualSO3IdentityGramChart
#print axioms actualSO3IdentityGramChart_inverse_smooth
#print axioms actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
end CannasHarness.Chapter22ActualSO3GramIdentityChart
