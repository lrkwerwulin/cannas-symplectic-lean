import CannasHarness.Chapter21ActualHW16HermitianTracePrimitive

/-! Actual velocities of unitary curves and the sign-sensitive cyclic
trace comparison with the orbit form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

theorem hw16UnitaryCurve_velocity_adjoint (A : ℝ → U) {t : ℝ} {V : M}
    (hA : HasDerivAt (fun s : ℝ => (A s : M)) V t) :
    star V = -(star (A t:M) * V * star (A t:M)) := by
  have hd := (hw16HasDerivAt_star hA).mul hA
  change HasDerivAt (fun s : ℝ => star (A s:M) * (A s:M))
    (star V * (A t:M) + star (A t:M) * V) t at hd
  have hEq : (fun s : ℝ => star (A s:M)*(A s:M)) = (fun _ : ℝ => (1:M)) :=
    funext fun s => (Unitary.mem_iff.mp (A s).property).1
  rw [hEq] at hd
  have h1 : (A t:M) * star (A t:M) = 1 := (Unitary.mem_iff.mp (A t).property).2
  have hV := congrArg (fun Z : M => Z * star (A t:M))
    (hd.unique (hasDerivAt_const t (1:M)))
  change (star V * (A t:M) + star (A t:M)*V) * star (A t:M) = 0 * star (A t:M) at hV
  rw [Matrix.add_mul,mul_assoc (star V) (A t:M) (star (A t:M)),h1,mul_one,zero_mul] at hV
  exact eq_neg_iff_add_eq_zero.mpr hV

theorem hw16Unitary_rightVelocity_skew (A : U) (V : M)
    (hV : star V = -(star (A:M)*V*star (A:M))) :
    (V*star (A:M))ᴴ = -(V*star (A:M)) := by
  have h1 : (A:M) * star (A:M) = 1 := (Unitary.mem_iff.mp A.property).2
  rw [← Matrix.star_eq_conjTranspose,star_mul,star_star,hV,Matrix.mul_neg,
    ← mul_assoc (A:M) (star (A:M)*V) (star (A:M)),
    ← mul_assoc (A:M) (star (A:M)) V,h1,one_mul]

theorem hw16UnitaryCurve_conjugation_hasDerivAt (ξ : H) (A : ℝ → U) {t : ℝ} {V : M}
    (hA : HasDerivAt (fun s : ℝ => (A s:M)) V t) :
    HasDerivAt (fun s : ℝ => ((A s • ξ : H):M))
      ((V*star (A t:M))*((A t • ξ : H):M) - ((A t • ξ : H):M)*(V*star (A t:M))) t := by
  have h := (hA.mul_const (ξ:M)).mul (hw16HasDerivAt_star hA)
  change HasDerivAt (fun s : ℝ => (A s:M)*(ξ:M)*star (A s:M))
    (V*(ξ:M)*star (A t:M)+(A t:M)*(ξ:M)*star V) t at h
  let B : M := V * star (A t:M)
  let η : M := (A t:M)*(ξ:M)*star (A t:M)
  have hU : star (A t:M) * (A t:M) = 1 := (Unitary.mem_iff.mp (A t).property).1
  have h1 : V*(ξ:M)*star (A t:M) = B*η := by
    symm
    change (V * star (A t:M))*((A t:M)*(ξ:M)*star (A t:M)) = _
    calc
      (V * star (A t:M))*((A t:M)*(ξ:M)*star (A t:M)) =
          V * ((star (A t:M)*(A t:M))*(ξ:M)*star (A t:M)) := by simp only [mul_assoc]
      _ = V*(ξ:M)*star (A t:M) := by rw [hU,one_mul,←mul_assoc]
  have h2 : (A t:M)*(ξ:M)*star V = -(η * B) := by
    rw [hw16UnitaryCurve_velocity_adjoint A hA,Matrix.mul_neg]
    congr 1
    simp only [η,B,mul_assoc]
  rw [h1,h2,← sub_eq_add_neg] at h
  exact h

private theorem hw16Trace_unitary_cyclic_pair (A : U) (ξ V W : M) :
    Matrix.trace (((V*star (A:M))*(W*star (A:M)))*((A:M)*ξ*star (A:M))) =
      Matrix.trace (ξ*((star (A:M)*V)*(star (A:M)*W))) := by
  have hU : star (A:M)*(A:M) = 1 := (Unitary.mem_iff.mp A.property).1
  calc
    Matrix.trace (((V*star (A:M))*(W*star (A:M)))*((A:M)*ξ*star (A:M))) =
        Matrix.trace (((V*star (A:M)*W)*((star (A:M)*(A:M))*ξ))*star (A:M)) := by
      congr 1
      simp only [mul_assoc]
    _ = Matrix.trace (((V*star (A:M)*W)*ξ)*star (A:M)) := by rw [hU,one_mul]
    _ = Matrix.trace (star (A:M)*((V*star (A:M)*W)*ξ)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((star (A:M)*(V*star (A:M)*W))*ξ) := by simp only [mul_assoc]
    _ = Matrix.trace (ξ*(star (A:M)*(V*star (A:M)*W))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ξ*((star (A:M)*V)*(star (A:M)*W))) := by
      congr 1
      simp only [mul_assoc]

/-- The native ambient derivative has the printed posited plus-i sign after
restriction to actual unitary tangent velocities, with no factor of two. -/
theorem hw16TracePrimitive_unitary_compare (ξ : H) (A : U) (V W : M)
    (hV : star V = -(star (A:M)*V*star (A:M)))
    (hW : star W = -(star (A:M)*W*star (A:M))) :
    -(Complex.I * Matrix.trace ((ξ:M)*(star V*W-star W*V))).re =
      hw16OmegaRealForm (↑(A • ξ : H)) (V*star (A:M)) (W*star (A:M)) := by
  let a : M := A
  have hSub : star V*W-star W*V =
      -((star a*V)*(star a*W) - (star a*W)*(star a*V)) := by
    rw [hV,hW,Matrix.neg_mul,Matrix.neg_mul,neg_sub_neg,neg_sub]
    simp only [a,mul_assoc]
  rw [hSub,Matrix.mul_neg,Matrix.trace_neg,mul_neg,Complex.neg_re,neg_neg,
    hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral]
  change (Complex.I * Matrix.trace ((ξ:M)*((star a*V)*(star a*W)-(star a*W)*(star a*V)))).re =
    (Complex.I * Matrix.trace (((V*star a)*(W*star a)-(W*star a)*(V*star a))*
      (a*(ξ:M)*star a))).re
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
    hw16Trace_unitary_cyclic_pair A (ξ:M) V W,hw16Trace_unitary_cyclic_pair A (ξ:M) W V]

#print axioms hw16UnitaryCurve_velocity_adjoint
#print axioms hw16Unitary_rightVelocity_skew
#print axioms hw16UnitaryCurve_conjugation_hasDerivAt
#print axioms hw16TracePrimitive_unitary_compare
end CannasHarness.Smooth.Ch21HW16
