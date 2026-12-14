import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Cannas §25.3: actual real special-linear conjugation does not
preserve any positive bilinear form on the trace-zero matrix space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
namespace CannasHarness.Smooth.Ch25SL2R

abbrev RealMat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev RealSL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

def realTraceZero : Submodule ℝ RealMat2 :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℝ ℝ)

abbrev RealTraceZero := ↥realTraceZero

theorem realTraceZero_iff (A : RealMat2) : A ∈ realTraceZero ↔ Matrix.trace A = 0 :=
  LinearMap.mem_ker

def realSL2MatrixAd (g : RealSL2) (X : RealTraceZero) : RealTraceZero :=
  ⟨g.val * X.val * (g⁻¹).val,by
    change Matrix.trace (g.val*X.val*(g⁻¹).val) = 0
    have he : (g⁻¹).val*g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [Matrix.trace_mul_cycle,he,one_mul]
    exact (realTraceZero_iff X.val).mp X.property⟩

def sl2Dilator : RealSL2 := ⟨!![2,0;0,1/2],by norm_num [Matrix.det_fin_two_of]⟩
def sl2Undilator : RealSL2 := ⟨!![1/2,0;0,2],by norm_num [Matrix.det_fin_two_of]⟩

theorem sl2Dilator_inv : sl2Dilator⁻¹ = sl2Undilator := by
  have hm : sl2Dilator * sl2Undilator = 1 := by
    apply Subtype.ext
    change (!![2,0;0,(1/2 : ℝ)] : RealMat2)*!![1/2,0;0,2] = 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  calc
    _ = sl2Dilator⁻¹ * 1 := (mul_one _).symm
    _ = sl2Dilator⁻¹*(sl2Dilator*sl2Undilator) := by rw [hm]
    _ = _ := by rw [←mul_assoc,inv_mul_cancel,one_mul]

def traceZeroE : RealTraceZero :=
  ⟨!![0,1;0,0],(realTraceZero_iff _).mpr (by simp [Matrix.trace,Fin.sum_univ_two])⟩

theorem traceZeroE_ne_zero : traceZeroE ≠ 0 := by
  intro h
  have he := congrArg (fun X : RealTraceZero => X.val 0 1) h
  norm_num [traceZeroE] at he

theorem sl2Dilator_conj_expands_E :
    realSL2MatrixAd sl2Dilator traceZeroE = (4 : ℝ) • traceZeroE := by
  apply Subtype.ext
  change (sl2Dilator : RealMat2) * (!![0,1;0,0] : RealMat2) *
    ((sl2Dilator⁻¹ : RealSL2) : RealMat2) = (4 : ℝ) • (!![0,1;0,0] : RealMat2)
  rw [sl2Dilator_inv]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sl2Dilator,sl2Undilator,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply]

def sl2AdInvariantPairing (B : RealTraceZero →ₗ[ℝ] RealTraceZero →ₗ[ℝ] ℝ) : Prop :=
  ∀ (g : RealSL2) (X Y : RealTraceZero),
    B (realSL2MatrixAd g X) (realSL2MatrixAd g Y) = B X Y

theorem sl2InvariantPairing_E_isotropic
    (B : RealTraceZero →ₗ[ℝ] RealTraceZero →ₗ[ℝ] ℝ)
    (hB : sl2AdInvariantPairing B) :
    B traceZeroE traceZeroE = 0 := by
  have h := hB sl2Dilator traceZeroE traceZeroE
  rw [sl2Dilator_conj_expands_E] at h
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  linarith

theorem no_positive_SL2R_Ad_invariant_bilinear :
    ¬ ∃ B : RealTraceZero →ₗ[ℝ] RealTraceZero →ₗ[ℝ] ℝ,
      (∀ X : RealTraceZero, X ≠ 0 → 0 < B X X) ∧ sl2AdInvariantPairing B := by
  rintro ⟨B,hpos,hinv⟩
  exact (ne_of_gt (hpos traceZeroE traceZeroE_ne_zero)) (sl2InvariantPairing_E_isotropic B hinv)

#print axioms realSL2MatrixAd
#print axioms sl2Dilator_conj_expands_E
#print axioms sl2InvariantPairing_E_isotropic
#print axioms no_positive_SL2R_Ad_invariant_bilinear
end CannasHarness.Smooth.Ch25SL2R
