import CannasHarness.Chapter21ActualHW16SpectralFlagAssembly

/-! The original Hermitian fixed-spectrum set and the literal orthogonal
spectral-flag data are equivalent. All fibres, including repeated eigenvalues,
are retained; in the simple case they give the ordered orthogonal lines. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

/-- The actual unitary conjugation as a ring homomorphism. -/
def hw16UnitaryMatrixConjugationHom (A : U) : M →+* M where
  toFun T := (A:M) * T * (A:M)ᴴ
  map_one' := by
    rw [mul_one]
    exact Matrix.mem_unitaryGroup_iff.mp A.property
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_mul' X Y := by
    have hA : (A:M)ᴴ * (A:M) = 1 := Matrix.mem_unitaryGroup_iff'.mp A.property
    calc
      (A:M) * (X * Y) * (A:M)ᴴ = (A:M) * X * ((A:M)ᴴ * (A:M)) * Y * (A:M)ᴴ := by
        rw [hA,mul_one,Matrix.mul_assoc (A:M) X Y]
      _ = ((A:M) * X * (A:M)ᴴ) * ((A:M) * Y * (A:M)ᴴ) := by simp only [Matrix.mul_assoc]

theorem hw16UnitaryMatrixConjugationHom_smul (A : U) (c : ℂ) (T : M) :
    hw16UnitaryMatrixConjugationHom A (c • T) = c • hw16UnitaryMatrixConjugationHom A T := by
  change (A:M) * (c • T) * (A:M)ᴴ = c • ((A:M) * T * (A:M)ᴴ)
  rw [Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype ι] [DecidableEq ι] in
def hw16FlagEigenIndicator (ls : ι → ℝ) (r : Set.range ls) (i : ι) : ℝ :=
  if ls i = r.val then 1 else 0

omit [Fintype ι] in
def hw16FlagBlockDiagonal (ls : ι → ℝ) (r : Set.range ls) : H :=
  hw16RealDiagonal (hw16FlagEigenIndicator ls r)

omit [Fintype ι] in
private theorem hw16FlagBlockDiagonal_coe (ls : ι → ℝ) (r : Set.range ls) :
    (hw16FlagBlockDiagonal ls r : M) =
      Matrix.diagonal (fun i => (hw16FlagEigenIndicator ls r i : ℂ)) := rfl

private theorem hw16FlagBlockDiagonal_idempotent (ls : ι → ℝ) (r : Set.range ls) :
    (hw16FlagBlockDiagonal ls r : M) * (hw16FlagBlockDiagonal ls r : M) = (hw16FlagBlockDiagonal ls r : M) := by
  rw [hw16FlagBlockDiagonal_coe,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : ls i = r.val <;> simp [hw16FlagEigenIndicator,h]

private theorem hw16FlagBlockDiagonal_orthogonal (ls : ι → ℝ) (r s : Set.range ls) (hrs : r ≠ s) :
    (hw16FlagBlockDiagonal ls r : M) * (hw16FlagBlockDiagonal ls s : M) = 0 := by
  rw [hw16FlagBlockDiagonal_coe,hw16FlagBlockDiagonal_coe,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_zero]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : ls i = r.val
  · have hs : r.val ≠ s.val := fun hs => hrs (Subtype.ext hs)
    simp [hw16FlagEigenIndicator,h,hs]
  · simp [hw16FlagEigenIndicator,h]

private theorem hw16FlagBlockDiagonal_sum (ls : ι → ℝ) (w : Set.range ls → ℂ) :
    (∑ r, w r • (hw16FlagBlockDiagonal ls r : M)) =
      Matrix.diagonal (fun i => w ⟨ls i,⟨i,rfl⟩⟩) := by
  classical
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,hw16FlagBlockDiagonal_coe]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    let r : Set.range ls := ⟨ls i,⟨i,rfl⟩⟩
    rw [Finset.sum_eq_single r]
    · simp [r,hw16FlagEigenIndicator]
    · intro s _ hs
      have hh : ls i ≠ s.val := fun h => hs (Subtype.ext h.symm)
      simp [hw16FlagEigenIndicator,hh]
    · simp
  · simp [Matrix.diagonal_apply_ne _ hij]

private theorem hw16FlagBlockDiagonal_eigenMultiplicity (ls : ι → ℝ) (r : Set.range ls) :
    hw16ActualEigenMultiplicity (hw16FlagBlockDiagonal ls r : M) 1 =
      Nat.card (hw16RealEigenvalueFiber ls r) := by
  change hw16ActualEigenMultiplicity
    (hw16RealDiagonal (hw16FlagEigenIndicator ls r) : M) 1 = _
  rw [hw16ActualEigenMultiplicity_realDiagonal]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  by_cases h : ls i = r.val <;> simp [hw16FlagEigenIndicator,h]

/-- The actual mutually orthogonal spectral projectors obtained by conjugating the
literal diagonal coordinate blocks. -/
def hw16SpectralFlag_ofUnitary (ls : ι → ℝ) (A : U) : Hw16OrthogonalSpectralFlag ls where
  projector r := A • hw16FlagBlockDiagonal ls r
  idempotent r := by
    change hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M) *
      hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M) =
        hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M)
    rw [← map_mul,hw16FlagBlockDiagonal_idempotent]
  orthogonal r s hrs := by
    change hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M) *
      hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls s : M) = 0
    rw [← map_mul,hw16FlagBlockDiagonal_orthogonal ls r s hrs,map_zero]
  total := by
    change ∑ r, hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M) = 1
    rw [← map_sum]
    have h : (∑ r : Set.range ls, (hw16FlagBlockDiagonal ls r : M)) = 1 := by
      simpa only [one_smul,Matrix.diagonal_one] using hw16FlagBlockDiagonal_sum ls (fun _ => (1:ℂ))
    rw [h,map_one]
  multiplicity r := (hw16ActualEigenMultiplicity_smul A (hw16FlagBlockDiagonal ls r) 1).trans
    (hw16FlagBlockDiagonal_eigenMultiplicity ls r)

theorem hw16SpectralFlag_ofUnitary_assemble (ls : ι → ℝ) (A : U) :
    (hw16SpectralFlag_ofUnitary ls A).assemble = A • hw16RealDiagonal ls := by
  apply Subtype.ext
  rw [Hw16OrthogonalSpectralFlag.assemble_coe]
  change ∑ r : Set.range ls, ((r.val:ℝ):ℂ) •
    hw16UnitaryMatrixConjugationHom A (hw16FlagBlockDiagonal ls r : M) =
      hw16UnitaryMatrixConjugationHom A (hw16RealDiagonal ls : M)
  simp_rw [← hw16UnitaryMatrixConjugationHom_smul]
  rw [← map_sum,hw16FlagBlockDiagonal_sum]
  rfl

/-- Actual equivalence for arbitrary multiplicity partitions. The flag is
exactly the family of spectral projections onto the orthogonal eigenspaces. -/
def homework16_4_fixedSpectrum_orthogonalFlagEquiv (ls : ι → ℝ) :
    Hw16OrthogonalSpectralFlag ls ≃ hw16HermitianFixedSpectrum ls :=
  Equiv.ofBijective (fun flag => ⟨flag.assemble,flag.assemble_mem_fixedSpectrum⟩) ⟨
    fun _ _ h => Hw16OrthogonalSpectralFlag.assemble_injective (congrArg Subtype.val h),by
      intro ξ
      have hξ : (ξ:H) ∈ MulAction.orbit U (hw16RealDiagonal ls) :=
        Eq.mp (congrArg (fun S : Set H => (ξ:H) ∈ S)
          (homework16_1_fixedSpectrum_eq_actualUnitaryOrbit ls)) ξ.property
      obtain ⟨A,ha⟩ := hξ
      exact ⟨hw16SpectralFlag_ofUnitary ls A,
        Subtype.ext ((hw16SpectralFlag_ofUnitary_assemble ls A).trans ha)⟩⟩

theorem homework16_4_fixedSpectrum_flag_subspace (ls : ι → ℝ)
    (ξ : hw16HermitianFixedSpectrum ls) (r : Set.range ls) :
    ((homework16_4_fixedSpectrum_orthogonalFlagEquiv ls).symm ξ).subspace r =
      hw16ActualEigenspace ((ξ:H):M) ((r.val:ℝ):ℂ) := by
  let Q := (homework16_4_fixedSpectrum_orthogonalFlagEquiv ls).symm ξ
  have h : Q.assemble = (ξ:H) :=
    congrArg Subtype.val ((homework16_4_fixedSpectrum_orthogonalFlagEquiv ls).apply_symm_apply ξ)
  change Q.subspace r = _
  rw [← Q.assemble_eigenspace,h]

/-- The simple-spectrum case gives literal one-dimensional eigenspaces, one
for each distinct eigenvalue; orthogonality and spanning are provided above. -/
theorem homework16_4_simpleSpectrum_literal_eigenlines (ls : ι → ℝ) (hls : Function.Injective ls)
    (ξ : hw16HermitianFixedSpectrum ls) (r : Set.range ls) :
    Module.finrank ℂ (hw16ActualEigenspace ((ξ:H):M) ((r.val:ℝ):ℂ)) = 1 := by
  rw [← homework16_4_fixedSpectrum_flag_subspace ls ξ r]
  exact Hw16OrthogonalSpectralFlag.subspace_is_line_of_injective _ hls r

#print axioms hw16SpectralFlag_ofUnitary
#print axioms hw16SpectralFlag_ofUnitary_assemble
#print axioms homework16_4_fixedSpectrum_orthogonalFlagEquiv
#print axioms homework16_4_fixedSpectrum_flag_subspace
#print axioms homework16_4_simpleSpectrum_literal_eigenlines
end CannasHarness.Smooth.Ch21HW16
