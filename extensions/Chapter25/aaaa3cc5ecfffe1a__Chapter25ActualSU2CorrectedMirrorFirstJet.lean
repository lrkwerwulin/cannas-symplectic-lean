import CannasHarness.Chapter25ActualSU2CorrectedMirrorWord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Entrywise native real derivatives prove that the exact mirror
correction changes none of the six actual first jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch25SU2

theorem su2CommNormalizer_hasDerivAt_zero (w : ℂ) :
    HasDerivAt (fun t : ℝ => su2CommNormalizer t w) 0 0 := by
  have hp : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hr : HasDerivAt (fun t : ℝ => commutatorRadicand t w) 0 0 := by
    simpa [commutatorRadicand] using (hp.mul_const (Complex.normSq w)).const_add 1
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (commutatorRadicand t w)) 0 0 := by
    simpa using hr.sqrt (ne_of_gt (commutatorRadicand_pos 0 w))
  change HasDerivAt ((fun t : ℝ => Real.sqrt (commutatorRadicand t w))⁻¹) 0 0
  simpa only [neg_zero,zero_div] using
    hs.inv (ne_of_gt (Real.sqrt_pos.mpr (commutatorRadicand_pos 0 w)))

theorem rationalSU2Path_entry_hasDerivAt_zero (w : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (rationalSU2Path w t).val i j) (offDiagonalSkew w i j) 0 := by
  have hf : HasDerivAt (fun t : ℝ => (1 : Matrix2) i j + t • offDiagonalSkew w i j)
      (offDiagonalSkew w i j) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (offDiagonalSkew w i j)).const_add
      ((1 : Matrix2) i j)
  have he : (fun t : ℝ => (rationalSU2Path w t).val i j) =
      (fun t : ℝ => su2CommNormalizer t w) •
        (fun t : ℝ => (1 : Matrix2) i j + t • offDiagonalSkew w i j) := by
    funext t
    change (rationalSU2Path w t).val i j =
      su2CommNormalizer t w • ((1 : Matrix2) i j+t • offDiagonalSkew w i j)
    simp only [rationalSU2Path_matrix,Matrix.smul_apply,Matrix.add_apply]
  rw [he]
  simpa only [su2CommNormalizer_zero,one_smul,zero_smul,add_zero] using
    (su2CommNormalizer_hasDerivAt_zero w).smul hf

theorem correctedMirrorSecondFactor_entry_continuousAt (u v : ℂ) (i j : Fin 2) :
    ContinuousAt (fun t : ℝ => correctedMirrorSecondFactor u v t i j) 0 := by
  let D := offDiagonalSkew v*offDiagonalSkew u-offDiagonalSkew u*offDiagonalSkew v
  have hv (a b : Fin 2) : ContinuousAt (fun t : ℝ => ((rationalSU2Path v t)⁻¹).val a b) 0 := by
    simpa only [rationalSU2Path_neg_is_inverse] using
      (rationalSU2Path_entry_hasDerivAt_zero (-v) a b).continuousAt
  have hm : ContinuousAt (fun t : ℝ => (D*((rationalSU2Path v t)⁻¹).val) i j) 0 := by
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact (continuousAt_const.mul (hv 0 j)).add (continuousAt_const.mul (hv 1 j))
  exact (((su2CommNormalizer_continuous u).mul
    (su2CommNormalizer_continuous v)).continuousAt).smul hm

private theorem hasDerivAt_sq_smul_continuousAt {f : ℝ → ℂ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ => t^2 • f t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hEq : slope (fun t : ℝ => t^2 • f t) 0 =ᶠ[𝓝[≠] (0 : ℝ)] fun t => t • f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    rw [slope_def_module,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul,sub_zero,smul_smul,
      pow_two,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  have hl : Tendsto (fun t : ℝ => t • f t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (continuousAt_id.smul hf).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  exact hl.congr' hEq.symm

theorem correctedMirrorGenerator_diff_hasDerivAt_zero (u v : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (correctedMirrorGenerator u v t).val i j -
      (rationalSU2Path u t).val i j) 0 0 := by
  have he : (fun t : ℝ => (correctedMirrorGenerator u v t).val i j -
      (rationalSU2Path u t).val i j) =
      fun t : ℝ => t^2 • correctedMirrorSecondFactor u v t i j := by
    funext t
    exact congrArg (fun A : Matrix2 => A i j) (correctedMirrorGenerator_diff_exact u v t)
  rw [he]
  exact hasDerivAt_sq_smul_continuousAt (correctedMirrorSecondFactor_entry_continuousAt u v i j)

theorem correctedMirrorGenerator_entry_hasDerivAt_zero (u v : ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (correctedMirrorGenerator u v t).val i j) (offDiagonalSkew u i j) 0 := by
  have he : (fun t : ℝ => (correctedMirrorGenerator u v t).val i j) =
      (fun t : ℝ => (correctedMirrorGenerator u v t).val i j - (rationalSU2Path u t).val i j) +
        (fun t : ℝ => (rationalSU2Path u t).val i j) :=
    funext (fun t => (sub_add_cancel ((correctedMirrorGenerator u v t).val i j)
      ((rationalSU2Path u t).val i j)).symm)
  rw [he]
  simpa only [zero_add] using (correctedMirrorGenerator_diff_hasDerivAt_zero u v i j).add
    (rationalSU2Path_entry_hasDerivAt_zero u i j)

def mirrorTupleFirstJet (u v : ℂ) : Fin 3 → Matrix2 × Matrix2 :=
  ![(0,0),(offDiagonalSkew u,offDiagonalSkew v),(offDiagonalSkew u,offDiagonalSkew (-v))]

/-- The real derivative is identical on all six entries of the tuple, as
a matrix entry derivative, without imposing any general tangent lifting. -/
theorem correctedMirrorTuple_same_firstJet (z : Circle) (u v : ℂ) (k : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => ((correctedMirrorTuple z u v t k).1).val i j)
      ((mirrorTupleFirstJet u v k).1 i j) 0 ∧
    HasDerivAt (fun t : ℝ => ((correctedMirrorTuple z u v t k).2).val i j)
      ((mirrorTupleFirstJet u v k).2 i j) 0 ∧
    HasDerivAt (fun t : ℝ => ((genusThreeCommutatorVariation z u v u (-v) t k).1).val i j)
      ((mirrorTupleFirstJet u v k).1 i j) 0 ∧
    HasDerivAt (fun t : ℝ => ((genusThreeCommutatorVariation z u v u (-v) t k).2).val i j)
      ((mirrorTupleFirstJet u v k).2 i j) 0 := by
  have hu := rationalSU2Path_entry_hasDerivAt_zero u i j
  have hv := rationalSU2Path_entry_hasDerivAt_zero v i j
  have hv' := rationalSU2Path_entry_hasDerivAt_zero (-v) i j
  have hc := correctedMirrorGenerator_entry_hasDerivAt_zero u v i j
  have h₁ : HasDerivAt (fun _ : ℝ => (stockCircleTorus z).val i j) 0 0 := hasDerivAt_const _ _
  have h₂ : HasDerivAt (fun _ : ℝ => (1 : SU2).val i j) 0 0 := hasDerivAt_const _ _
  fin_cases k
  · exact ⟨h₁,h₂,h₁,h₂⟩
  · exact ⟨hu,hv,hu,hv⟩
  · refine ⟨hc,?_,hu,hv'⟩
    change HasDerivAt (fun t : ℝ => ((rationalSU2Path v t)⁻¹).val i j)
      (offDiagonalSkew (-v) i j) 0
    simpa only [rationalSU2Path_neg_is_inverse] using hv'

#print axioms su2CommNormalizer_hasDerivAt_zero
#print axioms rationalSU2Path_entry_hasDerivAt_zero
#print axioms correctedMirrorSecondFactor_entry_continuousAt
#print axioms correctedMirrorGenerator_diff_hasDerivAt_zero
#print axioms correctedMirrorGenerator_entry_hasDerivAt_zero
#print axioms correctedMirrorTuple_same_firstJet
end CannasHarness.Smooth.Ch25SU2
