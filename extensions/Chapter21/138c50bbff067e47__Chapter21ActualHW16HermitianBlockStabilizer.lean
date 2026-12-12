import CannasHarness.Chapter21ActualHW16HermitianDiagonalization
import CannasHarness.Chapter21ActualHW16HermitianStabilizerVelocities
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The stabilizer consists exactly of the literal unitary blocks on all distinct
eigenvalue fibres. Repeated eigenvalues give full unitary factors, not circles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16HermitianUnitaryAction

abbrev hw16RealEigenvalueFiber (ls : ι → ℝ) (r : Set.range ls) :=
  {i : ι // ls i = r.val}

scoped instance hw16EigenvalueRangeFintype (ls : ι → ℝ) : Fintype (Set.range ls) :=
  (Set.finite_range ls).fintype

scoped instance hw16RealEigenvalueFiberFintype (ls : ι → ℝ) (r : Set.range ls) :
    Fintype (hw16RealEigenvalueFiber ls r) := Fintype.ofFinite _

open scoped CannasHarness.Smooth.Ch21HW16

omit [Fintype ι] [DecidableEq ι] in
def hw16EigenvalueBlocks_reindex (ls : ι → ℝ) :
    ι ≃ (Σ r : Set.range ls, hw16RealEigenvalueFiber ls r) where
  toFun i := ⟨⟨ls i,⟨i,rfl⟩⟩,⟨i,rfl⟩⟩
  invFun a := a.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨r,hr⟩,⟨i,hi⟩⟩
    change ls i = r at hi
    subst r
    rfl

private def hw16BlockReindex (ls : ι → ℝ) :
    M ≃+* Matrix (Σ r : Set.range ls, hw16RealEigenvalueFiber ls r)
                 (Σ r : Set.range ls, hw16RealEigenvalueFiber ls r) ℂ :=
  Matrix.reindexRingEquiv ℂ (hw16EigenvalueBlocks_reindex ls)

omit [DecidableEq ι] in
private theorem hw16BlockReindex_conjTranspose (ls : ι → ℝ) (A : M) :
    (hw16BlockReindex ls A)ᴴ = hw16BlockReindex ls Aᴴ := rfl

private theorem hw16BlockReindex_mem_unitary (ls : ι → ℝ) (A : M) :
    hw16BlockReindex ls A ∈ Matrix.unitaryGroup _ ℂ ↔ A ∈ U := by
  simp only [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  rw [hw16BlockReindex_conjTranspose, ← map_mul, ← map_one (hw16BlockReindex ls)]
  exact (hw16BlockReindex ls).injective.eq_iff

theorem homework16_1_realDiagonal_stabilizer_entries (ls : ι → ℝ) (A : U) :
    A ∈ hw16HermitianStabilizer (hw16RealDiagonal ls) ↔
      ∀ i j, ls i ≠ ls j → (A:M) i j = 0 :=
  (hw16HermitianStabilizer_mem_iff (hw16RealDiagonal ls) A).trans
    (hw16CommuteRealDiagonal_iff (A:M) ls)

private theorem hw16RealDiagonal_stabilizer_blockDiagonal
    (ls : ι → ℝ) (A : hw16HermitianStabilizer (hw16RealDiagonal ls)) :
    Matrix.blockDiagonal' (Matrix.blockDiag' (hw16BlockReindex ls (A:U))) =
      hw16BlockReindex ls (A:U) := by
  classical
  ext ⟨r,i⟩ ⟨s,j⟩
  by_cases hs : r = s
  · subst s
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiag'_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hs]
    have hij : ls (i:ι) ≠ ls (j:ι) := by
      rw [i.property,j.property]
      exact fun he => hs (Subtype.ext he)
    exact ((homework16_1_realDiagonal_stabilizer_entries ls A).mp A.property i j hij).symm

/-- The literal product of unitary groups on the repeated spectral blocks. -/
abbrev hw16SpectralUnitaryBlocks (ls : ι → ℝ) :=
  ∀ r : Set.range ls, Matrix.unitaryGroup (hw16RealEigenvalueFiber ls r) ℂ

private def hw16BlockStabilizer_assemble (ls : ι → ℝ) (Q : hw16SpectralUnitaryBlocks ls) :
    hw16HermitianStabilizer (hw16RealDiagonal ls) := by
  classical
  let B := Matrix.blockDiagonal' fun r => (Q r :
    Matrix (hw16RealEigenvalueFiber ls r) (hw16RealEigenvalueFiber ls r) ℂ)
  let A : M := (hw16BlockReindex ls).symm B
  have hA : A ∈ U := by
    apply (hw16BlockReindex_mem_unitary ls A).mp
    have he : hw16BlockReindex ls A = B := (hw16BlockReindex ls).apply_symm_apply B
    rw [he,Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    dsimp only [B]
    rw [Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
    have hQ (r : Set.range ls) := Matrix.mem_unitaryGroup_iff.mp (Q r).property
    simp only [Matrix.star_eq_conjTranspose] at hQ
    simp only [hQ]
    exact Matrix.blockDiagonal'_one
  refine ⟨⟨A,hA⟩,(homework16_1_realDiagonal_stabilizer_entries ls ⟨A,hA⟩).mpr ?_⟩
  intro i j hij
  have he : (hw16EigenvalueBlocks_reindex ls i).1 ≠ (hw16EigenvalueBlocks_reindex ls j).1 :=
    fun he => hij (congrArg Subtype.val he)
  change B (hw16EigenvalueBlocks_reindex ls i) (hw16EigenvalueBlocks_reindex ls j) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ he

private theorem hw16BlockStabilizer_assemble_reindex (ls : ι → ℝ)
    (Q : hw16SpectralUnitaryBlocks ls) :
    hw16BlockReindex ls (hw16BlockStabilizer_assemble ls Q : U) =
      Matrix.blockDiagonal' fun r => (Q r :
        Matrix (hw16RealEigenvalueFiber ls r) (hw16RealEigenvalueFiber ls r) ℂ) :=
  (hw16BlockReindex ls).apply_symm_apply _

private def hw16BlockStabilizer_assembleHom (ls : ι → ℝ) :
    hw16SpectralUnitaryBlocks ls →* hw16HermitianStabilizer (hw16RealDiagonal ls) where
  toFun := hw16BlockStabilizer_assemble ls
  map_one' := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    apply (hw16BlockReindex ls).injective
    change hw16BlockReindex ls (hw16BlockStabilizer_assemble ls 1 : U) = hw16BlockReindex ls 1
    rw [hw16BlockStabilizer_assemble_reindex,map_one]
    exact Matrix.blockDiagonal'_one
  map_mul' Q W := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    apply (hw16BlockReindex ls).injective
    change hw16BlockReindex ls (hw16BlockStabilizer_assemble ls (Q*W) : U) =
      hw16BlockReindex ls ((hw16BlockStabilizer_assemble ls Q : U) *
        (hw16BlockStabilizer_assemble ls W : U) : M)
    rw [map_mul,hw16BlockStabilizer_assemble_reindex,hw16BlockStabilizer_assemble_reindex,
      hw16BlockStabilizer_assemble_reindex]
    exact Matrix.blockDiagonal'_mul _ _

/-- A group isomorphism, assembled from actual block matrices and their adjoints;
each block has size equal to that eigenvalue's multiplicity. -/
def homework16_1_realDiagonal_stabilizerBlocks (ls : ι → ℝ) :
    hw16SpectralUnitaryBlocks ls ≃* hw16HermitianStabilizer (hw16RealDiagonal ls) := by
  classical
  apply MulEquiv.ofBijective (hw16BlockStabilizer_assembleHom ls)
  constructor
  · intro Q W h
    change hw16BlockStabilizer_assemble ls Q = hw16BlockStabilizer_assemble ls W at h
    have hh := congrArg (fun a : hw16HermitianStabilizer (hw16RealDiagonal ls) =>
      hw16BlockReindex ls (a:U)) h
    rw [hw16BlockStabilizer_assemble_reindex,hw16BlockStabilizer_assemble_reindex] at hh
    have hb := Matrix.blockDiagonal'_injective hh
    funext r
    exact Subtype.ext (congrFun hb r)
  · intro A
    let B := hw16BlockReindex ls (A:U)
    have hB := (hw16BlockReindex_mem_unitary ls (A:U)).mpr (A:U).property
    change B ∈ Matrix.unitaryGroup _ ℂ at hB
    have hB' : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB
    have hBD : Matrix.blockDiagonal' (Matrix.blockDiag' B) = B :=
      hw16RealDiagonal_stabilizer_blockDiagonal ls A
    let Q (r : Set.range ls) := Matrix.blockDiag' B r
    have hQ (r : Set.range ls) : Q r ∈ Matrix.unitaryGroup _ ℂ := by
      have he : Matrix.blockDiagonal' (fun s => Q s * (Q s)ᴴ) =
          Matrix.blockDiagonal' (1 : ∀ s : Set.range ls,
            Matrix (hw16RealEigenvalueFiber ls s) (hw16RealEigenvalueFiber ls s) ℂ) := by
        rw [Matrix.blockDiagonal'_mul,Matrix.blockDiagonal'_one]
        change Matrix.blockDiagonal' (Matrix.blockDiag' B) *
          Matrix.blockDiagonal' (fun s => (Matrix.blockDiag' B s)ᴴ) = 1
        rw [← Matrix.blockDiagonal'_conjTranspose,hBD,hB']
      exact Matrix.mem_unitaryGroup_iff.mpr (congrFun (Matrix.blockDiagonal'_injective he) r)
    refine ⟨fun r => ⟨Q r,hQ r⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (hw16BlockReindex ls).injective
    change hw16BlockReindex ls (hw16BlockStabilizer_assemble ls (fun r => ⟨Q r,hQ r⟩) : U) = B
    rw [hw16BlockStabilizer_assemble_reindex]
    exact hBD

/-- Stabilizers at conjugate basepoints are carried by the actual group conjugation. -/
def hw16HermitianStabilizer_conjugation {ξ η : H} {A : U} (hA : A • ξ = η) :
    hw16HermitianStabilizer ξ ≃* hw16HermitianStabilizer η :=
  MulAction.stabilizerEquivStabilizer (G := U) hA.symm

#print axioms hw16EigenvalueBlocks_reindex
#print axioms homework16_1_realDiagonal_stabilizer_entries
#print axioms homework16_1_realDiagonal_stabilizerBlocks
#print axioms hw16HermitianStabilizer_conjugation
end CannasHarness.Smooth.Ch21HW16
