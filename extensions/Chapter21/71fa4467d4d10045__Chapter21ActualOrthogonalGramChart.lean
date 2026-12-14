import CannasHarness.Chapter21ActualOrthogonalSignSheets
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
Cannas da Silva §21.2, PDF136 printed p.128 b003: actual local charts
on the original full real O(n), including every orientation-reversing
matrix. Gram coordinates are centered using Qᵀ A and take values in
the genuine skew-matrix vector space. This does not install a global
smooth atlas or assert connectedness of a determinant sheet.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set Filter Function Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

namespace CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalSignSheets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ

private def transposed : M →L[ℝ] M :=
  (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap

private def symPart : M →L[ℝ] M :=
  (1/2 : ℝ) • (transposed + ContinuousLinearMap.id ℝ M)

def gramSkewModel : Submodule ℝ M := symPart.ker
abbrev GramSkew := ↥(gramSkewModel (ι := ι))

local notation "K" => GramSkew (ι := ι)

omit [DecidableEq ι] in
theorem gramSkew_iff (A : M) : A ∈ gramSkewModel ↔ Aᵀ = -A := by
  change (1/2 : ℝ) • (Aᵀ + A) = 0 ↔ _
  rw [smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0)]
  exact eq_neg_iff_add_eq_zero.symm

omit [DecidableEq ι] in
private theorem symPart_transpose (A : M) : (symPart A)ᵀ = symPart A := by
  change ((1/2 : ℝ) • (Aᵀ + A))ᵀ = (1/2 : ℝ) • (Aᵀ + A)
  rw [transpose_smul,transpose_add,transpose_transpose,add_comm]

omit [DecidableEq ι] in
private theorem symPart_eq_self {A : M} (h : Aᵀ = A) : symPart A = A := by
  change (1/2 : ℝ) • (Aᵀ + A) = A
  rw [h,← two_smul ℝ A,smul_smul]
  norm_num

private def skewPart : M →L[ℝ] M := ContinuousLinearMap.id ℝ M - symPart

omit [DecidableEq ι] in
private theorem skewPart_mem (A : M) : skewPart A ∈ gramSkewModel := by
  change symPart (A - symPart A) = 0
  rw [map_sub,symPart_eq_self (symPart_transpose A),sub_self]

private def skewProjection : M →L[ℝ] K :=
  skewPart.codRestrict gramSkewModel skewPart_mem

omit [DecidableEq ι] in
private theorem skewProjection_val_of_mem {A : M} (h : A ∈ gramSkewModel) :
    (skewProjection A).val = A := by
  change A - symPart A = A
  have hz : symPart A = 0 := h
  rw [hz,sub_zero]

private def gramDefect (A : M) : M := (1/2 : ℝ) • (Aᵀ * A - 1)

private theorem gramDefect_transpose (A : M) :
    (gramDefect A)ᵀ = gramDefect A := by
  simp [gramDefect,transpose_mul]

private theorem gramDefect_zero_iff (A : M) :
    gramDefect A = 0 ↔ A ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [gramDefect,smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0),
    sub_eq_zero,mem_orthogonalGroup_iff']

private def gramAtIdentity (A : M) : M := skewPart (A - 1) + gramDefect A

private theorem gramAtIdentity_at_one : gramAtIdentity (1 : M) = 0 := by
  simp [gramAtIdentity,gramDefect]

private theorem gramAtIdentity_smooth : ContDiff ℝ ∞ (gramAtIdentity : M → M) := by
  have hT : ContDiff ℝ ∞ (fun A : M => Aᵀ) := by
    change ContDiff ℝ ∞ (transposed (ι := ι) : M → M)
    exact (transposed (ι := ι)).contDiff
  exact ((skewPart (ι := ι)).contDiff.comp (contDiff_id.sub contDiff_const)).add
    (((hT.mul contDiff_id).sub contDiff_const).const_smul (1/2 : ℝ))

private theorem gramAtIdentity_skew_iff (A : M) :
    gramAtIdentity A ∈ gramSkewModel ↔ A ∈ Matrix.orthogonalGroup ι ℝ := by
  change symPart (skewPart (A - 1) + gramDefect A) = 0 ↔ _
  have hz : symPart (skewPart (A - 1)) = 0 := skewPart_mem (A - 1)
  rw [map_add,hz,zero_add,symPart_eq_self (gramDefect_transpose A),gramDefect_zero_iff]

private theorem gramDefect_hasFDerivAt_one :
    HasFDerivAt gramDefect symPart (1 : M) := by
  have h := (transposed.hasFDerivAt (x := (1 : M))).mul'
    ((ContinuousLinearMap.id ℝ M).hasFDerivAt (x := (1 : M)))
  refine ((h.sub_const (1 : M)).const_smul (1/2 : ℝ)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro H
  change (1/2 : ℝ) • ((1 : M)ᵀ * H + Hᵀ * 1) =
    (1/2 : ℝ) • (Hᵀ + H)
  rw [transpose_one,one_mul,mul_one,add_comm]

private theorem gramAtIdentity_hasFDerivAt_one :
    HasFDerivAt gramAtIdentity (ContinuousLinearMap.id ℝ M) (1 : M) := by
  have hs : HasFDerivAt (fun A : M => skewPart (A - 1)) skewPart (1 : M) :=
    (skewPart.hasFDerivAt.comp (1 : M)
      ((ContinuousLinearMap.id ℝ M).hasFDerivAt.sub_const 1)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  refine (hs.add gramDefect_hasFDerivAt_one).congr_fderiv ?_
  rw [skewPart,sub_add_cancel]

/-- The exact linear matrix change A ↦ Qᵀ A, on all ambient matrices. -/
def orthogonalCentering (Q : O) : M ≃L[ℝ] M :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.mul ℝ M Q.valᵀ) (ContinuousLinearMap.mul ℝ M Q.val)
    (fun A => by
      change Q.val * (Q.valᵀ * A) = A
      rw [← mul_assoc,(mem_orthogonalGroup_iff ι ℝ).mp Q.property,one_mul])
    (fun A => by
      change Q.valᵀ * (Q.val * A) = A
      rw [← mul_assoc,(mem_orthogonalGroup_iff' ι ℝ).mp Q.property,one_mul])

theorem orthogonalCentering_apply (Q : O) (A : M) :
    orthogonalCentering Q A = Q.valᵀ * A := rfl

theorem orthogonalCentering_symm_apply (Q : O) (A : M) :
    (orthogonalCentering Q).symm A = Q.val * A := rfl

private theorem orthogonalCentering_at_center (Q : O) :
    orthogonalCentering Q Q.val = 1 :=
  (mem_orthogonalGroup_iff' ι ℝ).mp Q.property

/-- Centered on Q itself, including when det Q = −1. -/
def orthogonalGramMap (Q : O) (A : M) : M :=
  gramAtIdentity (orthogonalCentering Q A)

theorem orthogonalGramMap_at_center (Q : O) : orthogonalGramMap Q Q.val = 0 := by
  rw [orthogonalGramMap,orthogonalCentering_at_center,gramAtIdentity_at_one]

theorem orthogonalGramMap_isSkew_iff (Q : O) (A : M) :
    orthogonalGramMap Q A ∈ gramSkewModel ↔ A ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orthogonalGramMap,gramAtIdentity_skew_iff,orthogonalCentering_apply,
    mem_orthogonalGroup_iff',mem_orthogonalGroup_iff']
  rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc Q.val,
    (mem_orthogonalGroup_iff ι ℝ).mp Q.property,one_mul]

theorem orthogonalGramMap_smooth (Q : O) : ContDiff ℝ ∞ (orthogonalGramMap Q) :=
  gramAtIdentity_smooth.comp (orthogonalCentering Q).contDiff

theorem orthogonalGramMap_hasFDerivAt_center (Q : O) :
    HasFDerivAt (orthogonalGramMap Q) (orthogonalCentering Q : M →L[ℝ] M) Q.val := by
  have hb : HasFDerivAt gramAtIdentity (ContinuousLinearMap.id ℝ M)
      (orthogonalCentering Q Q.val) := by
    rw [orthogonalCentering_at_center]
    exact gramAtIdentity_hasFDerivAt_one
  exact (hb.comp Q.val (orthogonalCentering Q : M →L[ℝ] M).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.id_comp _)

private def ambientGramChart (Q : O) : OpenPartialHomeomorph M M :=
  (orthogonalGramMap_smooth Q).contDiffAt.toOpenPartialHomeomorph (orthogonalGramMap Q)
    (f' := orthogonalCentering Q) (orthogonalGramMap_hasFDerivAt_center Q) (by simp)

private theorem ambientGramChart_eval (Q : O) (A : M) :
    ambientGramChart Q A = orthogonalGramMap Q A := rfl

private theorem ambient_center_mem (Q : O) : Q.val ∈ (ambientGramChart Q).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source
    (f' := orthogonalCentering Q) (orthogonalGramMap_smooth Q).contDiffAt
    (orthogonalGramMap_hasFDerivAt_center Q) (by simp)

private def ambientRegular (Q : O) : Set M :=
  fderiv ℝ (orthogonalGramMap Q) ⁻¹' Set.range ((↑) : (M ≃L[ℝ] M) → (M →L[ℝ] M))

private theorem ambientRegular_open (Q : O) : IsOpen (ambientRegular Q) :=
  ContinuousLinearEquiv.isOpen.preimage ((orthogonalGramMap_smooth Q).continuous_fderiv (by simp))

private theorem ambientRegular_center (Q : O) : Q.val ∈ ambientRegular Q :=
  ⟨orthogonalCentering Q,(orthogonalGramMap_hasFDerivAt_center Q).fderiv.symm⟩

private def ambientChartSource (Q : O) : Set M :=
  (ambientGramChart Q).source ∩ (ambientRegular Q ∩ {A : M | 0 < A.det * Q.val.det})

private def ambientChartTarget (Q : O) : Set M :=
  (ambientGramChart Q).target ∩ (ambientGramChart Q).symm ⁻¹' ambientChartSource Q

private theorem ambientChartSource_open (Q : O) : IsOpen (ambientChartSource Q) := by
  have hdet : Continuous (Matrix.det : M → ℝ) := continuous_id.matrix_det
  exact (ambientGramChart Q).open_source.inter ((ambientRegular_open Q).inter
    (isOpen_lt continuous_const (hdet.mul continuous_const)))

private theorem ambientChartTarget_open (Q : O) : IsOpen (ambientChartTarget Q) :=
  (ambientGramChart Q).isOpen_inter_preimage_symm (ambientChartSource_open Q)

private theorem ambientChartSource_center (Q : O) : Q.val ∈ ambientChartSource Q := by
  refine ⟨ambient_center_mem Q,ambientRegular_center Q,?_⟩
  change 0 < Q.val.det * Q.val.det
  rcases orthogonal_det_sign Q with h | h <;> rw [h] <;> norm_num

private theorem ambientTarget_map (Q : O) {A : M} (hA : A ∈ ambientChartSource Q) :
    orthogonalGramMap Q A ∈ ambientChartTarget Q := by
  rw [← ambientGramChart_eval]
  refine ⟨(ambientGramChart Q).map_source hA.1,?_⟩
  change (ambientGramChart Q).symm (ambientGramChart Q A) ∈ ambientChartSource Q
  rw [(ambientGramChart Q).left_inv hA.1]
  exact hA

private theorem ambientInverse_left (Q : O) {A : M} (hA : A ∈ ambientChartSource Q) :
    (ambientGramChart Q).symm (orthogonalGramMap Q A) = A :=
  (ambientGramChart Q).left_inv hA.1

private theorem ambientInverse_right (Q : O) {X : M} (hX : X ∈ ambientChartTarget Q) :
    orthogonalGramMap Q ((ambientGramChart Q).symm X) = X :=
  (ambientGramChart Q).right_inv hX.1

private theorem ambientChartTarget_zero (Q : O) : (0 : M) ∈ ambientChartTarget Q := by
  have h := ambientTarget_map Q (ambientChartSource_center Q)
  rwa [orthogonalGramMap_at_center] at h

private theorem ambientInverse_zero (Q : O) : (ambientGramChart Q).symm (0 : M) = Q.val := by
  have h := ambientInverse_left Q (ambientChartSource_center Q)
  rwa [orthogonalGramMap_at_center] at h

private theorem ambientInverse_smooth (Q : O) :
    ContDiffOn ℝ ∞ (ambientGramChart Q).symm (ambientChartTarget Q) := by
  intro X hX
  obtain ⟨e,he⟩ := hX.2.2.1
  have hΦ : ContDiffAt ℝ ∞ (orthogonalGramMap Q) ((ambientGramChart Q).symm X) :=
    (orthogonalGramMap_smooth Q).contDiffAt
  have hD : HasFDerivAt (orthogonalGramMap Q) (e : M →L[ℝ] M) ((ambientGramChart Q).symm X) := by
    rw [he]
    exact (hΦ.differentiableAt (by simp)).hasFDerivAt
  exact ((ambientGramChart Q).contDiffAt_symm (f₀' := e) (a := X)
    hX.1 hD hΦ).contDiffWithinAt

private theorem ambientInverse_hasFDerivAt_zero (Q : O) :
    HasFDerivAt (ambientGramChart Q).symm ((orthogonalCentering Q).symm : M →L[ℝ] M) (0 : M) := by
  have hD : HasFDerivAt (ambientGramChart Q) (orthogonalCentering Q : M →L[ℝ] M)
      ((ambientGramChart Q).symm (0 : M)) := by
    rw [ambientInverse_zero]
    exact orthogonalGramMap_hasFDerivAt_center Q
  exact (ambientGramChart Q).hasFDerivAt_symm (f' := orthogonalCentering Q)
    (a := (0 : M)) (ambientChartTarget_zero Q).1 hD

/-- Actual source uses the original matrix subtype. -/
def orthogonalGramSource (Q : O) : Set O := Subtype.val ⁻¹' ambientChartSource Q

/-- Actual target is open in the real linear skew-matrix space. -/
def orthogonalGramTarget (Q : O) : Set K := Subtype.val ⁻¹' ambientChartTarget Q

def gramChartForwardExtension (Q : O) (A : M) : K :=
  skewProjection (orthogonalGramMap Q A)

theorem gramChartForwardExtension_smooth (Q : O) :
    ContDiff ℝ ∞ (gramChartForwardExtension Q) := by
  change ContDiff ℝ ∞ ((skewProjection (ι := ι) : M → K) ∘ orthogonalGramMap Q)
  exact (skewProjection (ι := ι)).contDiff.comp (orthogonalGramMap_smooth Q)

private def gramChartForward (Q A : O) : K := gramChartForwardExtension Q A.val

private theorem gramChartForward_val (Q A : O) :
    (gramChartForward Q A).val = orthogonalGramMap Q A.val :=
  skewProjection_val_of_mem ((orthogonalGramMap_isSkew_iff Q A.val).mpr A.property)

private def gramChartInverse (Q : O) (X : K) : O := by
  classical
  by_cases h : X ∈ orthogonalGramTarget Q
  · let A := (ambientGramChart Q).symm X.val
    have hΦ : orthogonalGramMap Q A = X.val := ambientInverse_right Q h
    have ho : A ∈ Matrix.orthogonalGroup ι ℝ := by
      rw [← orthogonalGramMap_isSkew_iff Q A,hΦ]
      exact X.property
    exact ⟨A,ho⟩
  · exact Q

private theorem gramChartInverse_val (Q : O) (X : K) (hX : X ∈ orthogonalGramTarget Q) :
    (gramChartInverse Q X).val = (ambientGramChart Q).symm X.val := by
  simp only [gramChartInverse,dif_pos hX]

private theorem forward_maps (Q : O) :
    MapsTo (gramChartForward Q) (orthogonalGramSource Q) (orthogonalGramTarget Q) := by
  intro A hA
  change (gramChartForward Q A).val ∈ ambientChartTarget Q
  rw [gramChartForward_val]
  exact ambientTarget_map Q hA

private theorem inverse_maps (Q : O) :
    MapsTo (gramChartInverse Q) (orthogonalGramTarget Q) (orthogonalGramSource Q) := by
  intro X hX
  change (gramChartInverse Q X).val ∈ ambientChartSource Q
  rw [gramChartInverse_val Q X hX]
  exact hX.2

private theorem inverse_val_smooth (Q : O) :
    ContDiffOn ℝ ∞ (fun X : K => (gramChartInverse Q X).val) (orthogonalGramTarget Q) := by
  have hc : ContDiffOn ℝ ∞ (fun X : K => X.val) (orthogonalGramTarget Q) :=
    ((gramSkewModel (ι := ι)).subtypeL.contDiff).contDiffOn
  have h : ContDiffOn ℝ ∞ (fun X : K => (ambientGramChart Q).symm X.val) (orthogonalGramTarget Q) :=
    (ambientInverse_smooth Q).comp hc (fun _ hX => hX)
  exact h.congr (gramChartInverse_val Q)

/-- Actual Gram chart around every original orthogonal matrix. The
negative determinant chart is on O(n) itself, not on an SO(n) proxy. -/
def actualOrthogonalGramChart (Q : O) : OpenPartialHomeomorph O K where
  toPartialEquiv :=
    { toFun := gramChartForward Q
      invFun := gramChartInverse Q
      source := orthogonalGramSource Q
      target := orthogonalGramTarget Q
      map_source' := forward_maps Q
      map_target' := inverse_maps Q
      left_inv' := by
        intro A hA
        apply Subtype.ext
        rw [gramChartInverse_val Q _ (forward_maps Q hA),gramChartForward_val]
        exact ambientInverse_left Q hA
      right_inv' := by
        intro X hX
        apply Subtype.ext
        rw [gramChartForward_val,gramChartInverse_val Q _ hX]
        exact ambientInverse_right Q hX }
  open_source := (ambientChartSource_open Q).preimage continuous_subtype_val
  open_target := (ambientChartTarget_open Q).preimage continuous_subtype_val
  continuousOn_toFun :=
    ((gramChartForwardExtension_smooth Q).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (inverse_val_smooth Q).continuousOn

theorem actualOrthogonalGramChart_source_same_det (Q A : O)
    (hA : A ∈ (actualOrthogonalGramChart Q).source) : A.val.det = Q.val.det := by
  have hs : 0 < A.val.det * Q.val.det := hA.2.2
  rcases orthogonal_det_sign A with ha | ha <;> rcases orthogonal_det_sign Q with hq | hq
  · exact ha.trans hq.symm
  · norm_num [ha,hq] at hs
  · norm_num [ha,hq] at hs
  · exact ha.trans hq.symm

theorem actualOrthogonalGramChart_at_center (Q : O) :
    Q ∈ (actualOrthogonalGramChart Q).source ∧ actualOrthogonalGramChart Q Q = 0 := by
  refine ⟨ambientChartSource_center Q,?_⟩
  apply Subtype.ext
  exact (gramChartForward_val Q Q).trans (orthogonalGramMap_at_center Q)

theorem actualOrthogonalGramChart_inverse_at_zero (Q : O) :
    (0 : K) ∈ (actualOrthogonalGramChart Q).target ∧ (actualOrthogonalGramChart Q).symm 0 = Q := by
  refine ⟨ambientChartTarget_zero Q,?_⟩
  apply Subtype.ext
  exact (gramChartInverse_val Q 0 (ambientChartTarget_zero Q)).trans (ambientInverse_zero Q)

theorem actualOrthogonalGramChart_forward_extension (Q A : O) :
    actualOrthogonalGramChart Q A = gramChartForwardExtension Q A.val := rfl

theorem actualOrthogonalGramChart_inverse_smooth (Q : O) :
    ContDiffOn ℝ ∞ (fun X : K => ((actualOrthogonalGramChart Q).symm X).val)
      (actualOrthogonalGramChart Q).target :=
  inverse_val_smooth Q

def orthogonalGramTangent (Q : O) : K →L[ℝ] M :=
  ((orthogonalCentering Q).symm : M →L[ℝ] M).comp gramSkewModel.subtypeL

theorem orthogonalGramTangent_eval (Q : O) (X : K) :
    orthogonalGramTangent Q X = Q.val * X.val := rfl

/-- Exact native tangent at the actual center of either sign sheet. -/
theorem actualOrthogonalGramChart_inverse_hasFDerivAt_zero (Q : O) :
    HasFDerivAt (fun X : K => ((actualOrthogonalGramChart Q).symm X).val)
      (orthogonalGramTangent Q) (0 : K) := by
  have h := (ambientInverse_hasFDerivAt_zero Q).comp (0 : K) gramSkewModel.subtypeL.hasFDerivAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(actualOrthogonalGramChart Q).open_target.mem_nhds
    (actualOrthogonalGramChart_inverse_at_zero Q).1] with X hX
  exact gramChartInverse_val Q X hX

#print axioms gramSkew_iff
#print axioms orthogonalGramMap_isSkew_iff
#print axioms orthogonalGramMap_hasFDerivAt_center
#print axioms gramChartForwardExtension_smooth
#print axioms actualOrthogonalGramChart
#print axioms actualOrthogonalGramChart_at_center
#print axioms actualOrthogonalGramChart_source_same_det
#print axioms actualOrthogonalGramChart_inverse_smooth
#print axioms actualOrthogonalGramChart_inverse_hasFDerivAt_zero

end CannasHarness.Chapter21ActualOrthogonalGramChart
