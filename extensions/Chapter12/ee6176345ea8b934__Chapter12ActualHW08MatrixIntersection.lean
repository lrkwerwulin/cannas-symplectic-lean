import CannasHarness.Chapter12ActualComplexMatrixRealification

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section

open Matrix Set
open scoped BigOperators

namespace CannasHarness.Smooth.HW08ActualMatrixGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The literal book form in the real-then-imaginary column convention. -/
def bookOmega₀Matrix (ι : Type*) [DecidableEq ι] : RealBlockMat ι :=
  Matrix.fromBlocks 0 (1 : Matrix ι ι ℝ) (-1) 0

omit [Fintype ι] in
theorem bookOmega₀Matrix_eq (ι : Type*) [DecidableEq ι] :
    bookOmega₀Matrix ι= -Matrix.J ι ℝ := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [bookOmega₀Matrix,Matrix.J,Matrix.fromBlocks]

theorem mem_symplecticGroup_iff_bookOmega₀ (A : RealBlockMat ι) :
    A∈Matrix.symplecticGroup ι ℝ ↔ Aᵀ*bookOmega₀Matrix ι*A=bookOmega₀Matrix ι := by
  rw [SymplecticGroup.mem_iff',bookOmega₀Matrix_eq,Matrix.mul_neg,Matrix.neg_mul,neg_inj]

/-- The actual image of GL(ι,ℂ) in real matrices under the displayed realification. -/
def realEmbeddedComplexGL : Set (RealBlockMat ι) :=
  Set.range (fun C : (Matrix ι ι ℂ)ˣ => complexMatrixRealBlock (C : Matrix ι ι ℂ))

/-- The actual image of the complex unitary group in real matrices. -/
def realEmbeddedComplexUnitary : Set (RealBlockMat ι) :=
  Set.range (fun C : Matrix.unitaryGroup ι ℂ => complexMatrixRealBlock (C : Matrix ι ι ℂ))

theorem realEmbeddedComplexGL_mem_isUnit {A : RealBlockMat ι} (hA : A∈realEmbeddedComplexGL) :
    IsUnit A := by
  obtain ⟨C,rfl⟩ := hA
  exact C.isUnit.map complexMatrixRealBlockMonoidHom

theorem realEmbeddedComplexGL_mem_commutesJ {A : RealBlockMat ι} (hA : A∈realEmbeddedComplexGL) :
    A*Matrix.J ι ℝ=Matrix.J ι ℝ*A := by
  obtain ⟨C,rfl⟩ := hA
  exact complexMatrixRealBlock_commutesJ (C : Matrix ι ι ℂ)

theorem hW8_realBlock_orthogonal_iff_unitary (C : Matrix ι ι ℂ) :
    complexMatrixRealBlock C∈Matrix.orthogonalGroup (ι⊕ι) ℝ ↔ C∈Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff,Matrix.mem_unitaryGroup_iff,
    ←complexMatrixRealBlock_star,←complexMatrixRealBlock_mul,←complexMatrixRealBlock_one]
  exact complexMatrixRealBlock_injective.eq_iff

theorem realEmbeddedComplexUnitary_mem_complexGL :
    realEmbeddedComplexUnitary (ι:=ι)⊆realEmbeddedComplexGL := by
  intro A hA
  obtain ⟨C,rfl⟩ := hA
  exact ⟨Unitary.toUnits C,rfl⟩

theorem realEmbeddedComplexUnitary_mem_orthogonal :
    realEmbeddedComplexUnitary (ι:=ι)⊆(Matrix.orthogonalGroup (ι⊕ι) ℝ : Set (RealBlockMat ι)) := by
  intro A hA
  obtain ⟨C,rfl⟩ := hA
  exact (hW8_realBlock_orthogonal_iff_unitary (C : Matrix ι ι ℂ)).mpr C.property

private theorem matrix_symplectic_of_orthogonal_and_commutesJ {A : RealBlockMat ι}
    (hO : A∈Matrix.orthogonalGroup (ι⊕ι) ℝ)
    (hC : A*Matrix.J ι ℝ=Matrix.J ι ℝ*A) : A∈Matrix.symplecticGroup ι ℝ := by
  rw [SymplecticGroup.mem_iff,hC,Matrix.mul_assoc,(Matrix.mem_orthogonalGroup_iff _ _).mp hO,mul_one]

theorem realEmbeddedComplexUnitary_mem_symplectic :
    realEmbeddedComplexUnitary (ι:=ι)⊆(Matrix.symplecticGroup ι ℝ : Set (RealBlockMat ι)) := by
  intro A hA
  exact matrix_symplectic_of_orthogonal_and_commutesJ
    (realEmbeddedComplexUnitary_mem_orthogonal hA)
    (realEmbeddedComplexGL_mem_commutesJ (realEmbeddedComplexUnitary_mem_complexGL hA))

private theorem matrix_commutesJ_of_symplectic_orthogonal {A : RealBlockMat ι}
    (hS : A∈Matrix.symplecticGroup ι ℝ) (hO : A∈Matrix.orthogonalGroup (ι⊕ι) ℝ) :
    A*Matrix.J ι ℝ=Matrix.J ι ℝ*A := by
  calc
    A*Matrix.J ι ℝ = (A*Matrix.J ι ℝ)*(Aᵀ*A) := by
      rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hO,mul_one]
    _ = ((A*Matrix.J ι ℝ)*Aᵀ)*A := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.J ι ℝ*A := by rw [SymplecticGroup.mem_iff.mp hS]

private theorem matrix_orthogonal_of_symplectic_and_commutesJ {A : RealBlockMat ι}
    (hS : A∈Matrix.symplecticGroup ι ℝ)
    (hC : A*Matrix.J ι ℝ=Matrix.J ι ℝ*A) : A∈Matrix.orthogonalGroup (ι⊕ι) ℝ := by
  have hJ : (-(Matrix.J ι ℝ))*Matrix.J ι ℝ=1 := by
    rw [Matrix.neg_mul,Matrix.J_squared,neg_neg]
  have hK : Matrix.J ι ℝ*(A*Aᵀ)=Matrix.J ι ℝ := by
    rw [←Matrix.mul_assoc,←hC]
    exact SymplecticGroup.mem_iff.mp hS
  apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
  calc
    A*Aᵀ = ((-(Matrix.J ι ℝ))*Matrix.J ι ℝ)*(A*Aᵀ) := by rw [hJ,one_mul]
    _ = (-(Matrix.J ι ℝ))*(Matrix.J ι ℝ*(A*Aᵀ)) := Matrix.mul_assoc _ _ _
    _ = 1 := by rw [hK,hJ]

theorem matrix_mem_realEmbeddedComplexUnitary_of_orthogonal_commutesJ {A : RealBlockMat ι}
    (hO : A∈Matrix.orthogonalGroup (ι⊕ι) ℝ)
    (hC : A*Matrix.J ι ℝ=Matrix.J ι ℝ*A) : A∈realEmbeddedComplexUnitary := by
  obtain ⟨C,rfl⟩ := exists_complexMatrixRealBlock_of_commutesJ A hC
  exact ⟨⟨C,(hW8_realBlock_orthogonal_iff_unitary C).mp hO⟩,rfl⟩

theorem matrices_hw8_2_all_pairs :
    let Sp : Set (RealBlockMat ι) := Matrix.symplecticGroup ι ℝ
    let O : Set (RealBlockMat ι) := Matrix.orthogonalGroup (ι⊕ι) ℝ
    let GL : Set (RealBlockMat ι) := realEmbeddedComplexGL
    let U : Set (RealBlockMat ι) := realEmbeddedComplexUnitary
    (Sp∩O=U) ∧ (Sp∩GL=U) ∧ (Sp∩U=U) ∧ (O∩GL=U) ∧ (O∩U=U) ∧ (GL∩U=U) := by
  intro Sp O GL U
  have hs : U⊆Sp := realEmbeddedComplexUnitary_mem_symplectic
  have ho : U⊆O := realEmbeddedComplexUnitary_mem_orthogonal
  have hg : U⊆GL := realEmbeddedComplexUnitary_mem_complexGL
  have hSO : Sp∩O⊆U := by
    rintro A ⟨hS,hO⟩
    exact matrix_mem_realEmbeddedComplexUnitary_of_orthogonal_commutesJ hO
      (matrix_commutesJ_of_symplectic_orthogonal hS hO)
  have hSG : Sp∩GL⊆U := by
    rintro A ⟨hS,hG⟩
    have hC := realEmbeddedComplexGL_mem_commutesJ hG
    exact matrix_mem_realEmbeddedComplexUnitary_of_orthogonal_commutesJ
      (matrix_orthogonal_of_symplectic_and_commutesJ hS hC) hC
  have hOG : O∩GL⊆U := by
    rintro A ⟨hO,hG⟩
    exact matrix_mem_realEmbeddedComplexUnitary_of_orthogonal_commutesJ hO
      (realEmbeddedComplexGL_mem_commutesJ hG)
  exact ⟨Subset.antisymm hSO (fun _ h => ⟨hs h,ho h⟩),
    Subset.antisymm hSG (fun _ h => ⟨hs h,hg h⟩),
    Subset.antisymm inter_subset_right (fun _ h => ⟨hs h,h⟩),
    Subset.antisymm hOG (fun _ h => ⟨ho h,hg h⟩),
    Subset.antisymm inter_subset_right (fun _ h => ⟨ho h,h⟩),
    Subset.antisymm inter_subset_right (fun _ h => ⟨hg h,h⟩)⟩

theorem hw8_2_all_four_in_real_GL :
    let Sp : Set (RealBlockMat ι) := Matrix.symplecticGroup ι ℝ
    let O : Set (RealBlockMat ι) := Matrix.orthogonalGroup (ι⊕ι) ℝ
    let GL : Set (RealBlockMat ι) := realEmbeddedComplexGL
    let U : Set (RealBlockMat ι) := realEmbeddedComplexUnitary
    Sp⊆{A | IsUnit A} ∧ O⊆{A | IsUnit A} ∧ GL⊆{A | IsUnit A} ∧ U⊆{A | IsUnit A} := by
  intro Sp O GL U
  refine ⟨?_,?_,(fun _ h => realEmbeddedComplexGL_mem_isUnit h),?_⟩
  · intro A h
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (SymplecticGroup.symplectic_det h)
  · intro A h
    exact ⟨⟨A,Aᵀ,(Matrix.mem_orthogonalGroup_iff _ _).mp h,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp h⟩,rfl⟩
  · intro A h
    exact realEmbeddedComplexGL_mem_isUnit (realEmbeddedComplexUnitary_mem_complexGL h)

#print axioms mem_symplecticGroup_iff_bookOmega₀
#print axioms hW8_realBlock_orthogonal_iff_unitary
#print axioms matrices_hw8_2_all_pairs
#print axioms hw8_2_all_four_in_real_GL
end CannasHarness.Smooth.HW08ActualMatrixGroups
