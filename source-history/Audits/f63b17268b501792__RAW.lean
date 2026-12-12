import CannasHarness.Chapter21ActualHW16HermitianSpectrumManifolds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Independent readout in dimension three: same eigenvalue set with distinct
multiplicities, and a genuinely off-diagonal unitary in a repeated block. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open CannasHarness.Smooth.Ch21HW16

namespace CannasHW16SpectrumRAW

local notation "M" => Matrix (Fin 3) (Fin 3) ℂ
local notation "U" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

def repeatedPos (i : Fin 3) : ℝ := if i = 2 then -1 else 2
def repeatedNeg (i : Fin 3) : ℝ := if i = 0 then 2 else -1

/-- The actual solution space of the matrix eigen-equation has dimension two. -/
theorem rawRepeatedPos_eigenMultiplicityTwo :
    Module.finrank ℂ (hw16ActualEigenspace (hw16RealDiagonal repeatedPos : M) (2:ℂ)) = 2 := by
  change hw16ActualEigenMultiplicity (hw16RealDiagonal repeatedPos : M) (2:ℂ) = 2
  rw [hw16ActualEigenMultiplicity_realDiagonal]
  have hc (i : Fin 3) : ((repeatedPos i : ℝ) : ℂ) = (2:ℂ) ↔ i ≠ 2 := by
    by_cases hi : i = 2 <;> norm_num [repeatedPos,hi]
  let E : {i : Fin 3 // (repeatedPos i : ℂ) = (2:ℂ)} ≃ Fin 2 :=
    { toFun := fun i => ⟨i.val.val,by
        have hi : i.val.val ≠ 2 := fun he => (hc _).mp i.property (Fin.ext he)
        have h := i.val.isLt
        omega⟩
      invFun := fun j => ⟨⟨j.val,by have h := j.isLt; omega⟩,(hc _).mpr (by
        intro he
        have hh := congrArg Fin.val he
        have h := j.isLt
        change j.val = 2 at hh
        omega)⟩
      left_inv := by intro i; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro j; apply Fin.ext; rfl }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem rawRepeatedNeg_eigenMultiplicityOne :
    Module.finrank ℂ (hw16ActualEigenspace (hw16RealDiagonal repeatedNeg : M) (2:ℂ)) = 1 := by
  change hw16ActualEigenMultiplicity (hw16RealDiagonal repeatedNeg : M) (2:ℂ) = 1
  rw [hw16ActualEigenMultiplicity_realDiagonal]
  have hc (i : Fin 3) : ((repeatedNeg i : ℝ) : ℂ) = (2:ℂ) ↔ i = 0 := by
    by_cases hi : i = 0 <;> norm_num [repeatedNeg,hi]
  letI : Unique {i : Fin 3 // (repeatedNeg i : ℂ) = (2:ℂ)} :=
    { default := ⟨0,(hc 0).mpr rfl⟩
      uniq := fun i => Subtype.ext ((hc i.val).mp i.property) }
  exact Nat.card_unique

theorem rawSameEigenvalueSet_notSameActualOrbit :
    Set.range repeatedPos = Set.range repeatedNeg ∧
      hw16RealDiagonal repeatedNeg ∉ MulAction.orbit U (hw16RealDiagonal repeatedPos) := by
  constructor
  · have hpos : Set.range repeatedPos = {(-1:ℝ), 2} := by
      ext r
      constructor
      · rintro ⟨i,rfl⟩
        by_cases h : i = 2 <;> simp [repeatedPos,h]
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨2,by norm_num [repeatedPos]⟩
        · exact ⟨0,by norm_num [repeatedPos,show (0:Fin 3) ≠ 2 by decide]⟩
    have hneg : Set.range repeatedNeg = {(-1:ℝ), 2} := by
      ext r
      constructor
      · rintro ⟨i,rfl⟩
        by_cases h : i = 0 <;> simp [repeatedNeg,h]
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨2,by norm_num [repeatedNeg,show (2:Fin 3) ≠ 0 by decide]⟩
        · exact ⟨0,by norm_num [repeatedNeg]⟩
    exact hpos.trans hneg.symm
  · rintro ⟨A,hA⟩
    change A • hw16RealDiagonal repeatedPos = hw16RealDiagonal repeatedNeg at hA
    have h := hw16ActualEigenMultiplicity_smul A (hw16RealDiagonal repeatedPos) (2:ℂ)
    rw [hA] at h
    change Module.finrank ℂ (hw16ActualEigenspace (hw16RealDiagonal repeatedNeg : M) (2:ℂ)) =
      Module.finrank ℂ (hw16ActualEigenspace (hw16RealDiagonal repeatedPos : M) (2:ℂ)) at h
    rw [rawRepeatedNeg_eigenMultiplicityOne,rawRepeatedPos_eigenMultiplicityTwo] at h
    omega

/-- The swap of the two actual equal-eigenvalue coordinates is a fixed point of
the stabilizer equation, with a nonzero off-diagonal entry. -/
theorem rawRepeatedSwapActuallyFixes :
    let A : U := hw16PermutationUnitary (Equiv.swap (0 : Fin 3) 1)
    A ∈ hw16HermitianStabilizer (hw16RealDiagonal repeatedPos) ∧ (A:M) 0 1 = 1 := by
  constructor
  · change hw16PermutationUnitary (Equiv.swap (0 : Fin 3) 1) • hw16RealDiagonal repeatedPos =
      hw16RealDiagonal repeatedPos
    apply hw16PermutationUnitary_smul_diagonal
    intro i
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    fin_cases i <;> norm_num [Equiv.swap_apply_def,repeatedPos,h02,h12]
  · change (if (1 : Fin 3) = (Equiv.swap (0 : Fin 3) 1) 0 then (1:ℂ) else 0) = 1
    rw [Equiv.swap_apply_left,if_pos rfl]

theorem rawPrintedFixedSpectrum (ls : Fin 3 → ℝ) :
    {ξ : H | ∀ z : ℂ, Module.finrank ℂ (hw16ActualEigenspace (ξ:M) z) =
      Nat.card {i : Fin 3 // (ls i : ℂ) = z}} =
      MulAction.orbit U (hw16RealDiagonal ls) :=
  homework16_1_fixedSpectrum_eq_actualUnitaryOrbit ls

theorem rawSimpleDiagonalTorus :
    Nonempty ((Fin 3 → Circle) ≃* hw16HermitianStabilizer
      (hw16RealDiagonal (fun i : Fin 3 => ((i.val:ℕ):ℝ)))) := by
  refine ⟨homework16_1_simpleSpectrum_diagonal_torus _ ?_⟩
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

#print axioms rawRepeatedPos_eigenMultiplicityTwo
#print axioms rawRepeatedNeg_eigenMultiplicityOne
#print axioms rawSameEigenvalueSet_notSameActualOrbit
#print axioms rawRepeatedSwapActuallyFixes
#print axioms rawPrintedFixedSpectrum
#print axioms rawSimpleDiagonalTorus
end CannasHW16SpectrumRAW
