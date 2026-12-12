import CannasHarness.Chapter30ActualStandardPairVolume
import CannasHarness.Receipt_7ff2f9ce43d21e26
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Real.Sqrt

/-! The reference-calibrated signed top coefficient is a
genuine square root up to sign of the native determinant of
every nondegenerate real skew form. The original chapter one
symplectic basis theorem is the sole inherited project object. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section
open Function Module
open scoped BigOperators Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

def bookNormalizedPairedVolume (B : LinearMap.BilinForm ℝ V) (v : PairIndex n→V) : ℝ :=
  bookPairedAlternating B v / bookPairReferenceConstant n

theorem book_paired_coefficient_of_reference_matrix (B : LinearMap.BilinForm ℝ V)
    (a : PairIndex n→V)
    (h : ∀ i j, B (a i) (a j)=bookPairReferenceEntry i j) :
    bookPairedAlternating B a=bookPairReferenceConstant n := by
  rw [book_paired_alternating_apply,bookPairReferenceConstant]
  simp_rw [h]

/-- Actual simultaneous real Darboux frames exist, not just a
supplied determinant identity. Remove the genuine radical from
the chapter-one full standard form and reindex its two halves. -/
theorem exists_book_paired_reference_basis [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (b : Basis (PairIndex n) ℝ V)
    (hSkew : ∀ x y, B x y= -B y x)
    (hNondeg : ∀ x, (∀ y, B x y=0)→x=0) :
    ∃ a : Basis (PairIndex n) ℝ V, ∀ i j, B (a i) (a j)=bookPairReferenceEntry i j := by
  obtain ⟨k,m,a,hRad,hL,hR,hCross⟩ := CannasHarness.standard_form B hSkew
  have hk : k=0 := by
    by_contra hk
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hk⟩
    exact a.ne_zero (Sum.inl i) (hNondeg _ (hRad i))
  subst k
  have hdimA := Module.finrank_eq_card_basis a
  have hdimB := Module.finrank_eq_card_basis b
  have hm : m=n := by
    simp at hdimA hdimB
    omega
  subst m
  let e : Fin 0 ⊕ (Fin n ⊕ Fin n) ≃ PairIndex n :=
    (Equiv.emptySum (Fin 0) _).trans ((Equiv.boolProdEquivSum (Fin n)).symm.trans
      (Equiv.prodComm Bool (Fin n)))
  let a' : Basis (PairIndex n) ℝ V := a.reindex e
  have h0 (i : Fin n) : a' (i,false)=a (Sum.inr (Sum.inl i)) := by
    simp [a',Basis.reindex_apply,e,Equiv.boolProdEquivSum]
  have h1 (i : Fin n) : a' (i,true)=a (Sum.inr (Sum.inr i)) := by
    simp [a',Basis.reindex_apply,e,Equiv.boolProdEquivSum]
  refine ⟨a',?_⟩
  rintro ⟨i,a0⟩ ⟨j,a1⟩
  cases a0 <;> cases a1
  · simp [h0,hL,bookPairReferenceEntry]
  · simp [h0,h1,hCross,bookPairReferenceEntry]
  · rw [hSkew (a' (i,true)) (a' (j,false))]
    by_cases he : i=j <;> simp [h0,h1,hCross,bookPairReferenceEntry,he,Ne.symm]
  · simp [h1,hR,bookPairReferenceEntry]

/-- Nonnegative coordinate density is the absolute value of
the actual normalized signed top coefficient. Invertibility
is inherited from the genuine linear standard basis. -/
theorem book_normalized_paired_volume_sqrt_det [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (b : Basis (PairIndex n) ℝ V)
    (hSkew : ∀ x y, B x y= -B y x)
    (hNondeg : ∀ x, (∀ y, B x y=0)→x=0) :
    Real.sqrt (LinearMap.BilinForm.toMatrix b B).det = |bookNormalizedPairedVolume B b| ∧
      bookNormalizedPairedVolume B b≠0 := by
  classical
  obtain ⟨a,ha⟩ := exists_book_paired_reference_basis B b hSkew hNondeg
  have hA : LinearMap.BilinForm.toMatrix a B=bookPairReferenceMatrix n := by
    ext i j
    simpa [bookPairReferenceMatrix] using ha i j
  have hD : (LinearMap.BilinForm.toMatrix b B).det=(a.det b)^2 := by
    have h := congrArg Matrix.det (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix a b B)
    simpa [Matrix.det_mul,Matrix.det_transpose,hA,book_pair_reference_matrix_det,Basis.det_apply,pow_two] using h.symm
  have hAlt := (bookPairedAlternating (n:=n) B).eq_smul_basis_det a
  have hv : bookNormalizedPairedVolume B b=a.det b := by
    have hE := congrArg (fun f : V [⋀^PairIndex n]→ₗ[ℝ] ℝ => f b) hAlt
    unfold bookNormalizedPairedVolume
    rw [hE,AlternatingMap.smul_apply,book_paired_coefficient_of_reference_matrix B a ha,smul_eq_mul]
    exact mul_div_cancel_left₀ _ (book_pair_reference_constant_pos n).ne'
  rw [hD,hv,Real.sqrt_sq_eq_abs]
  exact ⟨rfl,(a.isUnit_det b).ne_zero⟩

def bookNormalizedPairedAffinePolynomial (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) : ℝ[X] :=
  Polynomial.C (bookPairReferenceConstant n)⁻¹ * bookPairedAffinePolynomial B C v

theorem book_normalized_paired_affine_eval (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) (t : ℝ) :
    (bookNormalizedPairedAffinePolynomial B C v).eval t=bookNormalizedPairedVolume (B-t•C) v := by
  simp [bookNormalizedPairedAffinePolynomial,bookNormalizedPairedVolume,
    book_paired_affine_polynomial_eval,div_eq_mul_inv,mul_comm]

theorem book_normalized_paired_affine_degree (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) : (bookNormalizedPairedAffinePolynomial B C v).natDegree≤n :=
  (Polynomial.natDegree_C_mul_le _ _).trans (book_paired_affine_polynomial_degree B C v)

#print axioms book_paired_coefficient_of_reference_matrix
#print axioms exists_book_paired_reference_basis
#print axioms book_normalized_paired_volume_sqrt_det
#print axioms book_normalized_paired_affine_eval
#print axioms book_normalized_paired_affine_degree
end CannasHarness.Smooth.Ch30BookCircle
