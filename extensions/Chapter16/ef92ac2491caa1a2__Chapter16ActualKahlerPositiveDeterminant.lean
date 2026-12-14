import CannasHarness.Chapter17ActualKahlerRealTypeEleven
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-! The determinant of the actual Hermitian chart coefficient is
real and strictly positive. The proof uses the actual identity-to-H
positive segment and cannot cross a matrix with a nonzero kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators Matrix

namespace CannasHarness.Ch16KahlerTop
open Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem kahler_det_im_zero (H : Mat) (hh : ∀ j k, conj (H k j) = H j k) :
    H.det.im = 0 := by
  have hT : (starRingEnd ℂ).mapMatrix H = H.transpose := by
    ext j k
    exact hh k j
  have hs : conj H.det = H.det := by
    rw [(starRingEnd ℂ).map_det,hT,Matrix.det_transpose]
  have h := congrArg Complex.im hs
  rw [Complex.conj_im] at h
  linarith

theorem kahler_quadratic_mulVec (H : Mat) (v : V) :
    printedHermitianQuadratic H v = ∑ j, conj (v j) * (H *ᵥ v) j := by
  simp only [printedHermitianQuadratic,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem kahler_quadratic_one_positive (v : V) (hv : v ≠ 0) :
    0 < (printedHermitianQuadratic (1 : Mat) v).re := by
  rw [kahler_quadratic_mulVec,Matrix.one_mulVec,Complex.re_sum]
  have hn (j : Fin n) : 0 ≤ (conj (v j) * v j).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg (v j).re,sq_nonneg (v j).im]
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  apply Finset.sum_pos' (fun i _ => hn i)
  refine ⟨j,Finset.mem_univ j,?_⟩
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  by_cases hr : (v j).re = 0
  · have hi : (v j).im ≠ 0 := fun hi => hj (Complex.ext hr hi)
    nlinarith [sq_pos_of_ne_zero hi]
  · nlinarith [sq_pos_of_ne_zero hr,sq_nonneg (v j).im]

theorem kahler_det_ne_zero_of_positive (H : Mat)
    (hp : ∀ v : V, v ≠ 0 → 0 < (printedHermitianQuadratic H v).re) : H.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := hp v hv
  rw [kahler_quadratic_mulVec,hz] at h
  simp at h

theorem kahler_quadratic_add (H L : Mat) (v : V) :
    printedHermitianQuadratic (H+L) v =
      printedHermitianQuadratic H v + printedHermitianQuadratic L v := by
  simp only [printedHermitianQuadratic,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem kahler_quadratic_real_smul (H : Mat) (v : V) (t : ℝ) :
    printedHermitianQuadratic (t • H) v =
      (t : ℂ) * printedHermitianQuadratic H v := by
  simp only [printedHermitianQuadratic,Finset.mul_sum,Matrix.smul_apply,Complex.real_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

def kahlerPositiveMatrixSegment (H : Mat) (t : ℝ) : Mat :=
  (1-t) • (1 : Mat) + t • H

theorem kahler_matrix_segment_hermitian (H : Mat)
    (hh : ∀ j k, conj (H k j) = H j k) (t : ℝ) (j k : Fin n) :
    conj (kahlerPositiveMatrixSegment H t k j) = kahlerPositiveMatrixSegment H t j k := by
  have h₁ : conj ((1 : Mat) k j) = (1 : Mat) j k := by
    by_cases h : j = k <;> simp [Matrix.one_apply,h,eq_comm]
  simp only [kahlerPositiveMatrixSegment,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    map_add,map_mul,Complex.conj_ofReal,h₁,hh]

theorem kahler_matrix_segment_positive (H : Mat)
    (hp : ∀ v : V, v ≠ 0 → 0 < (printedHermitianQuadratic H v).re)
    (t : ℝ) (ht : t ∈ Icc 0 1) (v : V) (hv : v ≠ 0) :
    0 < (printedHermitianQuadratic (kahlerPositiveMatrixSegment H t) v).re := by
  simp only [kahlerPositiveMatrixSegment,kahler_quadratic_add,kahler_quadratic_real_smul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases ht₀ : t = 0
  · simpa [ht₀] using kahler_quadratic_one_positive v hv
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2) (kahler_quadratic_one_positive v hv).le)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht₀)) (hp v hv))

theorem kahler_matrix_segment_continuous (H : Mat) :
    Continuous (kahlerPositiveMatrixSegment H) := by
  apply continuous_matrix
  intro j k
  simp only [kahlerPositiveMatrixSegment,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
  fun_prop

theorem kahler_det_positive_of_hermitian_quadratic (H : Mat)
    (hh : ∀ j k, conj (H k j) = H j k)
    (hp : ∀ v : V, v ≠ 0 → 0 < (printedHermitianQuadratic H v).re) :
    0 < H.det.re := by
  let f := fun t : ℝ => (kahlerPositiveMatrixSegment H t).det.re
  have hf : Continuous f :=
    Complex.continuous_re.comp (kahler_matrix_segment_continuous H).matrix_det
  have h0 : f 0 = 1 := by simp [f,kahlerPositiveMatrixSegment]
  have h1 : f 1 = H.det.re := by simp [f,kahlerPositiveMatrixSegment]
  have hne (t : ℝ) (ht : t ∈ Icc 0 1) : f t ≠ 0 := by
    intro h
    exact kahler_det_ne_zero_of_positive _ (kahler_matrix_segment_positive H hp t ht)
      (Complex.ext h (kahler_det_im_zero _ (kahler_matrix_segment_hermitian H hh t)))
  rw [← h1]
  by_contra! h
  have hmid : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨h,by rw [h0]; norm_num⟩
  obtain ⟨t,ht,hz⟩ := (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn) hmid
  exact hne t ht hz

theorem nativeKahler_printed_det_real_positive {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (K : NativeKahlerTensor V M) (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    (nativeBookHermitian K a z).det.im = 0 ∧
      0 < (nativeBookHermitian K a z).det.re :=
  ⟨kahler_det_im_zero _ (nativeBookHermitian_conj K a z),
    kahler_det_positive_of_hermitian_quadratic _ (nativeBookHermitian_conj K a z)
      (nativeBookHermitian_positive K a z hz)⟩

#print axioms kahler_det_im_zero
#print axioms kahler_quadratic_mulVec
#print axioms kahler_quadratic_one_positive
#print axioms kahler_det_ne_zero_of_positive
#print axioms kahler_quadratic_add
#print axioms kahler_quadratic_real_smul
#print axioms kahler_matrix_segment_hermitian
#print axioms kahler_matrix_segment_positive
#print axioms kahler_matrix_segment_continuous
#print axioms kahler_det_positive_of_hermitian_quadratic
#print axioms nativeKahler_printed_det_real_positive

end CannasHarness.Ch16KahlerTop
