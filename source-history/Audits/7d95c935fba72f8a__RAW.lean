import CannasHarness.Chapter22ActualSO3CotangentJoint

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator Manifold
namespace CannasCh22GramJointRAW

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3CotangentJoint

private def Mz : Mat := Matrix.single 1 0 (1:ℝ) - Matrix.single 0 1 (1:ℝ)
private def Z : Skew :=
  ⟨Mz,(skewModel_mem_iff Mz).mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Mz,Matrix.single])⟩

private def e0 : Position := WithLp.toLp 2 ![1,0,0]
private def e1 : Position := WithLp.toLp 2 ![0,1,0]

private theorem rotate_e0 : gramSkewAt e0 Z = e1 := by
  rw [gramSkewAt_coordinates]
  ext i
  fin_cases i <;> norm_num [e0,e1,Z,Mz,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.single]

/-- The real z-axis tangent moves both the base and cotangent momentum
from e₀ to e₁ on the same actual nonconstant SO(3) action. -/
theorem actual_native_cotangent_z_axis_derivative :
    mfderiv (𝓘(ℝ,Skew)) ((𝓘(ℝ,Position)).prod (𝓘(ℝ,Cov)))
      (gramCotangentOrbit (phaseRieszPack (e0,e0))) (0:Skew) Z =
    (e1,rieszCovector e1) := by
  rw [(gramCotangentOrbit_hasMFDerivAt _).mfderiv]
  change (gramSkewAt e0 Z,rieszCovector (gramSkewAt (rieszVector (rieszCovector e0)) Z)) =
    (e1,rieszCovector e1)
  rw [rieszVector_covector,rotate_e0]

#print axioms actual_native_cotangent_z_axis_derivative
end CannasCh22GramJointRAW
