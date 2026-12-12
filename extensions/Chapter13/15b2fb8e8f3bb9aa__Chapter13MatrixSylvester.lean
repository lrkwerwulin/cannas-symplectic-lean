import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The true derivative of squaring at a positive definite real matrix
The Sylvester map X ↦ PX + XP is invertible on all real matrices. The
proof uses one fixed orthogonal eigenbasis at P, never a smoothly varying
choice of eigenbasis. This is the analytic derivative used for the
native smooth positive polar root in Cannas §13.1. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace CannasHarness.Smooth.Ch13MatrixSylvester

variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat := Matrix n n ℝ

/-- The literal linearized square, on the whole real matrix space. -/
def sylvester (P : Mat (n := n)) : Mat (n := n) →L[ℝ] Mat (n := n) :=
  ContinuousLinearMap.mul ℝ (Mat (n := n)) P +
    (ContinuousLinearMap.mul ℝ (Mat (n := n))).flip P

@[simp] theorem sylvester_apply (P X : Mat (n := n)) : sylvester P X = P * X + X * P := rfl

/-- Positivity rules out a zero eigenvalue sum, so the derivative has no kernel. -/
theorem sylvester_injective (P : Mat (n := n)) (hP : P.PosDef) :
    Function.Injective (sylvester P) := by
  apply (sylvester P).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro X hX
  let φ := Unitary.conjStarAlgAut ℝ (Mat (n := n)) hP.1.eigenvectorUnitary
  let D : Mat (n := n) := diagonal (RCLike.ofReal ∘ hP.1.eigenvalues)
  have hPD : φ D = P := hP.1.spectral_theorem.symm
  have hD : φ.symm P = D := by rw [← hPD,φ.symm_apply_apply]
  have hh := congrArg φ.symm hX
  change φ.symm (P * X + X * P) = φ.symm 0 at hh
  rw [map_add,map_mul,map_mul,map_zero,hD] at hh
  have hzero : φ.symm X = 0 := by
    ext i j
    have hij := congrArg (fun A : Mat (n := n) => A i j) hh
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      D, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hij
    have hp : hP.1.eigenvalues i + hP.1.eigenvalues j ≠ 0 :=
      ne_of_gt (add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j))
    apply (mul_eq_zero.mp (show (hP.1.eigenvalues i + hP.1.eigenvalues j) * φ.symm X i j = 0 by
      nlinarith [hij])).resolve_left hp
  exact φ.symm.injective (hzero.trans (map_zero _).symm)

/-- Actual continuous linear inverse of the derivative, not a supplied solver. -/
def sylvesterEquiv (P : Mat (n := n)) (hP : P.PosDef) : Mat (n := n) ≃L[ℝ] Mat (n := n) :=
  (LinearEquiv.ofBijective (sylvester P).toLinearMap
    ⟨sylvester_injective P hP,LinearMap.surjective_of_injective (sylvester_injective P hP)⟩).toContinuousLinearEquiv

/-- Exact Fréchet derivative of the square map in its native matrix norm. -/
theorem hasFDerivAt_square (P : Mat (n := n)) :
    HasFDerivAt (fun X : Mat (n := n) => X * X) (sylvester P) P := by
  have hh := (hasFDerivAt_id (𝕜 := ℝ) P).mul' (hasFDerivAt_id (𝕜 := ℝ) P)
  have he : sylvester P =
      P • ContinuousLinearMap.id ℝ (Mat (n := n)) +
        MulOpposite.op P • ContinuousLinearMap.id ℝ (Mat (n := n)) := by
    ext X
    rfl
  rw [he]
  exact hh

end CannasHarness.Smooth.Ch13MatrixSylvester
