import CannasHarness.Chapter12ActualHW08MatrixIntersection
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Matrix Set
open scoped BigOperators
open CannasHarness.Smooth.HW08ActualMatrixGroups

namespace RawCannasHomework8_2
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev RMat (n : ℕ) := Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ

def literalBlock {n : ℕ} (C : CMat n) : RMat n :=
  fromBlocks (C.map Complex.re) (-(C.map Complex.im))
    (C.map Complex.im) (C.map Complex.re)

def literalOmega (n : ℕ) : RMat n :=
  fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0

def bookSp (n : ℕ) : Set (RMat n) :=
  {A | Aᵀ * literalOmega n * A=literalOmega n}

def bookO (n : ℕ) : Set (RMat n) := {A | Aᵀ*A=1}

def bookComplexGL (n : ℕ) : Set (RMat n) :=
  {A | ∃ C : (CMat n)ˣ, literalBlock (C : CMat n)=A}

def bookU (n : ℕ) : Set (RMat n) :=
  {A | ∃ C : CMat n, C*Cᴴ=1 ∧ literalBlock C=A}

private theorem sp_native (n : ℕ) :
    bookSp n=(Matrix.symplecticGroup (Fin n) ℝ : Set (RMat n)) := by
  ext A
  exact (mem_symplecticGroup_iff_bookOmega₀ A).symm

private theorem orthogonal_native (n : ℕ) :
    bookO n=(Matrix.orthogonalGroup (Fin n⊕Fin n) ℝ : Set (RMat n)) := by
  ext A
  exact (Matrix.mem_orthogonalGroup_iff' _ _).symm

private theorem unitary_native (n : ℕ) :
    bookU n=realEmbeddedComplexUnitary (ι:=Fin n) := by
  ext A
  constructor
  · rintro ⟨C,h,rfl⟩
    refine ⟨⟨C,Matrix.mem_unitaryGroup_iff.mpr ?_⟩,rfl⟩
    simpa only [Matrix.star_eq_conjTranspose] using h
  · rintro ⟨C,rfl⟩
    exact ⟨(C : CMat n),by simpa only [Matrix.star_eq_conjTranspose]
      using Matrix.mem_unitaryGroup_iff.mp C.property,rfl⟩

theorem raw_literal_complex_action_realification (n : ℕ) (C : CMat n) (z : Fin n→ℂ) :
    literalBlock C *ᵥ Sum.elim (fun i => (z i).re) (fun i => (z i).im) =
      Sum.elim (fun i => ((C *ᵥ z) i).re) (fun i => ((C *ᵥ z) i).im) :=
  complexMatrixRealBlock_mulVec C z

theorem raw_original_homework8_2_pairwise_intersections (n : ℕ) :
    (bookSp n∩bookO n=bookU n) ∧ (bookSp n∩bookComplexGL n=bookU n) ∧
    (bookSp n∩bookU n=bookU n) ∧ (bookO n∩bookComplexGL n=bookU n) ∧
    (bookO n∩bookU n=bookU n) ∧ (bookComplexGL n∩bookU n=bookU n) := by
  rw [sp_native,orthogonal_native,unitary_native]
  exact matrices_hw8_2_all_pairs

theorem raw_homework8_2_all_in_real_general_linear (n : ℕ) :
    bookSp n⊆{A | IsUnit A} ∧ bookO n⊆{A | IsUnit A} ∧
    bookComplexGL n⊆{A | IsUnit A} ∧ bookU n⊆{A | IsUnit A} := by
  rw [sp_native,orthogonal_native,unitary_native]
  exact hw8_2_all_four_in_real_GL

#print axioms raw_literal_complex_action_realification
#print axioms raw_original_homework8_2_pairwise_intersections
#print axioms raw_homework8_2_all_in_real_general_linear
end RawCannasHomework8_2
