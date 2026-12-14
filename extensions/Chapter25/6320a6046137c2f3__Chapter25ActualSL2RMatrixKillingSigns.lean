import CannasHarness.Chapter25ActualSL2RPositiveAdObstruction

/-! The actual trace of two matrix-bracket adjoint operators on the
trace-zero real two-by-two algebra, in the concrete (a,b,c) coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Matrix
namespace CannasHarness.Smooth.Ch25SL2R

theorem realTraceZero_diag_relation (X : RealTraceZero) : X.val 1 1 = -X.val 0 0 := by
  have h := (realTraceZero_iff X.val).mp X.property
  simp only [Matrix.trace,Fin.sum_univ_two] at h
  change X.val 0 0 + X.val 1 1 = 0 at h
  linarith

def realTraceZero_fromCoords (v : Fin 3 → ℝ) : RealTraceZero :=
  ⟨!![v 0,v 1;v 2,-v 0],(realTraceZero_iff _).mpr (by simp [Matrix.trace,Fin.sum_univ_two])⟩

def realTraceZeroCoords : RealTraceZero ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![X.val 0 0,X.val 0 1,X.val 1 0]
  invFun := realTraceZero_fromCoords
  left_inv X := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (realTraceZero_diag_relation X).symm
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' X Y := by
    funext i
    fin_cases i <;> rfl
  map_smul' r X := by
    funext i
    fin_cases i <;> rfl

def realTraceZeroBracket (X Y : RealTraceZero) : RealTraceZero :=
  ⟨X.val*Y.val-Y.val*X.val,(realTraceZero_iff _).mpr (by rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self])⟩

def realTraceZeroAdMatrix (X : RealTraceZero) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,-X.val 1 0,X.val 0 1;
     -2*X.val 0 1,2*X.val 0 0,0;
      2*X.val 1 0,0,-2*X.val 0 0]

theorem realTraceZeroAdMatrix_actual (X Y : RealTraceZero) :
    (realTraceZeroAdMatrix X).mulVec (realTraceZeroCoords Y) =
      realTraceZeroCoords (realTraceZeroBracket X Y) := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Fin.sum_univ_two,realTraceZeroCoords,
      realTraceZeroAdMatrix,realTraceZeroBracket,Matrix.mul_apply,Matrix.sub_apply,
      realTraceZero_diag_relation] <;> ring

def realSL2KillingTrace (X Y : RealTraceZero) : ℝ :=
  Matrix.trace (realTraceZeroAdMatrix X*realTraceZeroAdMatrix Y)

theorem realSL2KillingTrace_pairing (X Y : RealTraceZero) :
    realSL2KillingTrace X Y =
      8*X.val 0 0*Y.val 0 0 + 4*(X.val 0 1*Y.val 1 0 + X.val 1 0*Y.val 0 1) := by
  simp [realSL2KillingTrace,Matrix.trace,Fin.sum_univ_three,realTraceZeroAdMatrix]
  ring

theorem realSL2KillingTrace_diagonal_form (X : RealTraceZero) :
    realSL2KillingTrace X X =
      8*(X.val 0 0)^2 + 2*(X.val 0 1+X.val 1 0)^2 - 2*(X.val 0 1-X.val 1 0)^2 := by
  rw [realSL2KillingTrace_pairing]
  ring

def traceZeroH : RealTraceZero :=
  realTraceZero_fromCoords ![1,0,0]

def traceZeroRotation : RealTraceZero :=
  realTraceZero_fromCoords ![0,1,-1]

theorem realSL2KillingTrace_H_positive : realSL2KillingTrace traceZeroH traceZeroH = 8 := by
  norm_num [realSL2KillingTrace_pairing,traceZeroH,realTraceZero_fromCoords]

theorem realSL2KillingTrace_rotation_negative :
    realSL2KillingTrace traceZeroRotation traceZeroRotation = -8 := by
  rw [realSL2KillingTrace_pairing]
  change 8*(0:ℝ)*0 + 4*(1*(-1)+(-1)*1) = -8
  norm_num

#print axioms realTraceZeroCoords
#print axioms realTraceZeroAdMatrix_actual
#print axioms realSL2KillingTrace_diagonal_form
#print axioms realSL2KillingTrace_H_positive
#print axioms realSL2KillingTrace_rotation_negative
end CannasHarness.Smooth.Ch25SL2R
