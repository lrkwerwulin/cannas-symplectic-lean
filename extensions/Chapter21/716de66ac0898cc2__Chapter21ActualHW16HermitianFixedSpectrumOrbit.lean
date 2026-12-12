import CannasHarness.Chapter21ActualHW16HermitianEigenspaceMultiplicity

/-! Actual Hermitian conjugacy classes are exactly the fixed-spectrum sets.
The proof matches entire eigenvalue fibres, so multiplicities are retained. -/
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

omit [Fintype ι] in
def hw16PermutationMatrix (e : Equiv.Perm ι) : M :=
  Matrix.of fun i j => if j = e i then 1 else 0

theorem hw16PermutationMatrix_mulVec (e : Equiv.Perm ι) (x : ι → ℂ) :
    hw16PermutationMatrix e *ᵥ x = x ∘ e := by
  funext i
  change ∑ j, (if j = e i then (1:ℂ) else 0) * x j = x (e i)
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype ι] in
theorem hw16PermutationMatrix_conjTranspose (e : Equiv.Perm ι) :
    (hw16PermutationMatrix e)ᴴ = hw16PermutationMatrix e.symm := by
  ext i j
  change star (if i = e j then (1:ℂ) else 0) = (if j = e.symm i then 1 else 0)
  by_cases h : i = e j
  · have h' : j = e.symm i := by rw [h,e.symm_apply_apply]
    rw [if_pos h,if_pos h',star_one]
  · have h' : j ≠ e.symm i := by
      intro hj
      apply h
      rw [hj,e.apply_symm_apply]
    rw [if_neg h,if_neg h',star_zero]

def hw16PermutationUnitary (e : Equiv.Perm ι) : U :=
  ⟨hw16PermutationMatrix e, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose,hw16PermutationMatrix_conjTranspose]
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec,hw16PermutationMatrix_mulVec,
      hw16PermutationMatrix_mulVec,Matrix.one_mulVec]
    funext i
    change x (e.symm (e i)) = x i
    rw [e.symm_apply_apply])⟩

/-- The actual unitary permutation action sends one literal eigenvalue ordering
to another. The equality hypothesis is only the chosen matching of coordinates. -/
theorem hw16PermutationUnitary_smul_diagonal (e : Equiv.Perm ι) (ls ms : ι → ℝ)
    (he : ∀ i, (ms (e i) : ℂ) = (ls i : ℂ)) :
    hw16PermutationUnitary e • hw16RealDiagonal ms = hw16RealDiagonal ls := by
  apply Subtype.ext
  change hw16PermutationMatrix e * Matrix.diagonal (fun i => (ms i : ℂ)) *
    (hw16PermutationMatrix e)ᴴ = Matrix.diagonal (fun i => (ls i : ℂ))
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hw16PermutationMatrix_mulVec,
    hw16PermutationMatrix_conjTranspose,hw16PermutationMatrix_mulVec]
  funext i
  change (Matrix.diagonal (fun j => (ms j : ℂ)) *ᵥ (x ∘ e.symm)) (e i) =
    (Matrix.diagonal (fun j => (ls j : ℂ)) *ᵥ x) i
  rw [Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,he,Function.comp_apply,e.symm_apply_apply]

def hw16HermitianFixedSpectrum (ls : ι → ℝ) : Set H :=
  {ξ | ∀ z : ℂ, hw16ActualEigenMultiplicity (ξ:M) z = Nat.card {i : ι // (ls i : ℂ) = z}}

omit [DecidableEq ι] in
private theorem hw16Eigenvalues_permutation_of_counts (ls ms : ι → ℝ)
    (h : ∀ z : ℂ, Nat.card {i : ι // (ls i : ℂ) = z} = Nat.card {i : ι // (ms i : ℂ) = z}) :
    ∃ e : Equiv.Perm ι, ∀ i, (ms (e i) : ℂ) = (ls i : ℂ) := by
  classical
  let E (z : ℂ) : {i : ι // (ls i : ℂ) = z} ≃ {i : ι // (ms i : ℂ) = z} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h z)
  exact ⟨Equiv.ofFiberEquiv E,Equiv.ofFiberEquiv_map E⟩

/-- Cannas HW16 (1), orbit equality for all dimensions and every real list, with
multiplicity as the complex eigenspace dimension. No distinct-spectrum premise. -/
theorem homework16_1_fixedSpectrum_eq_actualUnitaryOrbit (ls : ι → ℝ) :
    hw16HermitianFixedSpectrum ls = MulAction.orbit U (hw16RealDiagonal ls) := by
  ext ξ
  constructor
  · intro hξ
    change ∀ z : ℂ, hw16ActualEigenMultiplicity (ξ:M) z = Nat.card {i : ι // (ls i : ℂ) = z} at hξ
    obtain ⟨ms,A,hA⟩ := hw16Hermitian_exists_unitary_diagonal ξ
    have hc (z : ℂ) : Nat.card {i : ι // (ls i : ℂ) = z} = Nat.card {i : ι // (ms i : ℂ) = z} := by
      rw [← hw16ActualEigenMultiplicity_realDiagonal ms z,← hA,hw16ActualEigenMultiplicity_smul,hξ]
    obtain ⟨e,he⟩ := hw16Eigenvalues_permutation_of_counts ls ms hc
    let P := hw16PermutationUnitary e
    have hP : P • hw16RealDiagonal ms = hw16RealDiagonal ls :=
      hw16PermutationUnitary_smul_diagonal e ls ms he
    refine ⟨(P*A)⁻¹,?_⟩
    change (P*A)⁻¹ • hw16RealDiagonal ls = ξ
    apply inv_smul_eq_iff.mpr
    rw [mul_smul,hA,hP]
  · rintro ⟨A,hA⟩
    change A • hw16RealDiagonal ls = ξ at hA
    intro z
    rw [← hA,hw16ActualEigenMultiplicity_smul,hw16ActualEigenMultiplicity_realDiagonal]

/-- Every actual orbit is a fixed-spectrum set; the diagonalizing spectrum list
can be chosen for every Hermitian base point, not just for a supplied one. -/
theorem homework16_1_every_actualOrbit_is_fixedSpectrum (ξ : H) :
    ∃ ls : ι → ℝ, MulAction.orbit U ξ = hw16HermitianFixedSpectrum ls := by
  obtain ⟨ls,A,hA⟩ := hw16Hermitian_exists_unitary_diagonal ξ
  exact ⟨ls,by rw [homework16_1_fixedSpectrum_eq_actualUnitaryOrbit,← hA,MulAction.orbit_smul]⟩

#print axioms hw16PermutationUnitary
#print axioms hw16PermutationUnitary_smul_diagonal
#print axioms homework16_1_fixedSpectrum_eq_actualUnitaryOrbit
#print axioms homework16_1_every_actualOrbit_is_fixedSpectrum
end CannasHarness.Smooth.Ch21HW16
