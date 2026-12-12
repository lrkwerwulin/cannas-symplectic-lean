import CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold
open CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor
namespace RawActualNativeSliceHamiltonianTensor

abbrev X := ℝ×(ℝ×ℝ)
local notation "I" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,ℝ)
local instance charts : ChartedSpace X X := prodChartedSpace ℝ ℝ (ℝ×ℝ) (ℝ×ℝ)

theorem actual_native_slice_inclusion_third_only :
    (mfderiv J I (actualMarkedNativeSliceInclusion (2:ℝ) (3:ℝ):ℝ→X) 4 : ℝ→L[ℝ]X) (7:ℝ)=(0,0,7) := by
  have h := actualMarkedNativeSliceInclusion_hasMFDerivAt (D:=ℝ) (2:ℝ) (3:ℝ) (4:ℝ)
  exact congrArg (fun T:ℝ→L[ℝ]X↦T 7) h.mfderiv

def q : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := (2:ℝ) • ContinuousLinearMap.mul ℝ ℝ

theorem actual_nonlinear_slice_jet_signed_symmetric :
    let δ : ℝ→L[ℝ]ℝ := q 3+q.flip 3
    HasMFDerivAt J J (fun w:ℝ↦q w w) 3 δ ∧
    actualQuadraticSymmetricPair q 3 (-2)= -24 := by
  refine ⟨(actualQuadratic_hasFDerivAt q 3).hasMFDerivAt,?_⟩
  change (2:ℝ)*(3*(-2))+2*((-2)*3)= -24
  norm_num

end RawActualNativeSliceHamiltonianTensor

#print axioms CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor.actualMarkedNativeSliceInclusion_hasMFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor.actualNativeSliceGenerator_of_curves
#print axioms CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor.actualQuadratic_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeSliceHamiltonianTensor.actualNativeOriginalSliceTensor_from_quadraticMoment
#print axioms RawActualNativeSliceHamiltonianTensor.actual_native_slice_inclusion_third_only
#print axioms RawActualNativeSliceHamiltonianTensor.actual_nonlinear_slice_jet_signed_symmetric

