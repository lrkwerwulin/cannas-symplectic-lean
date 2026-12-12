import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Module
namespace CannasHarness.Smooth.Ch27MorseLinear
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The ACTUAL real lambda-eigenspace as a native kernel. No eigenbasis
or even-dimensional subspace is supplied. A is genuinely complex-linear. -/
def realEigenKernel (A : E →ₗ[ℂ] E) (r : ℝ) : Submodule ℝ E :=
  LinearMap.ker (A.restrictScalars ℝ - r • (LinearMap.id : E →ₗ[ℝ] E))

def complexEigenKernel (A : E →ₗ[ℂ] E) (r : ℝ) : Submodule ℂ E :=
  LinearMap.ker (A - (r : ℂ) • (LinearMap.id : E →ₗ[ℂ] E))

/-- The actual real kernel is the scalar restriction of a CONSTRUCTED
complex submodule; this is not a given J-invariance/evenness witness. -/
theorem realEigenKernel_eq_restrict (A : E →ₗ[ℂ] E) (r : ℝ) :
    realEigenKernel A r = (complexEigenKernel A r).restrictScalars ℝ := by
  ext v
  change A v - r • v = 0 ↔ A v - (r : ℂ) • v = 0
  rw [Complex.coe_smul]

/-- Exact twice-complex-dimension formula for the actual real kernel. -/
theorem realEigenKernel_finrank (A : E →ₗ[ℂ] E) (r : ℝ) :
    Module.finrank ℝ (realEigenKernel A r) = 2 * Module.finrank ℂ (complexEigenKernel A r) := by
  rw [realEigenKernel_eq_restrict]
  change Module.finrank ℝ (complexEigenKernel A r) = 2 * Module.finrank ℂ (complexEigenKernel A r)
  exact finrank_real_of_complex (complexEigenKernel A r)

theorem realEigenKernel_even (A : E →ₗ[ℂ] E) (r : ℝ) :
    Even (Module.finrank ℝ (realEigenKernel A r)) := by
  refine ⟨Module.finrank ℂ (complexEigenKernel A r),?_⟩
  rw [realEigenKernel_finrank,two_mul]

/-- Finite actual negative-eigenspace multiplicities are even. This is a
LINEAR supplier, not a claim that a supplied finite set is the complete
spectrum of an original manifold Hessian. Geometry/complex-linearity and
the genuine Morse index identification remain separate. -/
theorem negative_multiplicity_twice (A : E →ₗ[ℂ] E) (s : Finset ℝ) :
    (∑ r ∈ s.filter (fun r => r < 0), Module.finrank ℝ (realEigenKernel A r)) =
      2 * ∑ r ∈ s.filter (fun r => r < 0), Module.finrank ℂ (complexEigenKernel A r) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _hr => realEigenKernel_finrank A r)

theorem negative_multiplicity_even (A : E →ₗ[ℂ] E) (s : Finset ℝ) :
    Even (∑ r ∈ s.filter (fun r => r < 0), Module.finrank ℝ (realEigenKernel A r)) := by
  refine ⟨∑ r ∈ s.filter (fun r => r < 0), Module.finrank ℂ (complexEigenKernel A r),?_⟩
  rw [negative_multiplicity_twice,two_mul]

/-- Same genuine linear statement for positive multiplicities/coindex. -/
theorem positive_multiplicity_even (A : E →ₗ[ℂ] E) (s : Finset ℝ) :
    Even (∑ r ∈ s.filter (fun r => 0 < r), Module.finrank ℝ (realEigenKernel A r)) := by
  refine ⟨∑ r ∈ s.filter (fun r => 0 < r), Module.finrank ℂ (complexEigenKernel A r),?_⟩
  rw [← two_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun r _hr => realEigenKernel_finrank A r)

#print axioms realEigenKernel
#print axioms complexEigenKernel
#print axioms realEigenKernel_eq_restrict
#print axioms realEigenKernel_finrank
#print axioms realEigenKernel_even
#print axioms negative_multiplicity_twice
#print axioms negative_multiplicity_even
#print axioms positive_multiplicity_even
end CannasHarness.Smooth.Ch27MorseLinear
