import CannasHarness.Chapter28ActualMarkedHamiltonianPairing
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Chapter28ActualMarkedHamiltonianPairing
namespace RawActualMarkedHamiltonianPairing

local notation "I" => 𝓘(ℝ,ℝ)
def q : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := (2:ℝ) • ContinuousLinearMap.mul ℝ ℝ
def linear : ℝ→L[ℝ]ℝ := (3:ℝ) • ContinuousLinearMap.id ℝ ℝ
def f (x:ℝ) : ℝ := 5+linear x+q x x

/-- The quadratic is genuinely nonzero off center yet leaves the
prescribed linear term unchanged in the actual native center jet. -/
theorem actual_nonzero_quadratic_and_free_center_jet :
    HasMFDerivAt I I f 0 linear ∧ f 2=19 := by
  have hQ := actualNativeQuadratic_hasFDerivAt_zero q
  have hC : HasFDerivAt (fun _ : ℝ↦(5:ℝ)) (0:ℝ→L[ℝ]ℝ) (0:ℝ) := hasFDerivAt_const _ _
  have hL : HasFDerivAt linear linear (0:ℝ) := linear.hasFDerivAt
  let A : ℝ→L[ℝ]ℝ := 0+linear+0
  have h : HasFDerivAt f A 0 := (hC.add hL).add hQ
  have he : A=linear := by
    change ((0:ℝ→L[ℝ]ℝ)+linear+(0:ℝ→L[ℝ]ℝ))=linear
    rw [zero_add,add_zero]
  have hF : HasFDerivAt f linear 0 := he ▸ h
  refine ⟨hF.hasMFDerivAt,?_⟩
  change (5:ℝ)+3*2+2*(2*2)=19
  norm_num

end RawActualMarkedHamiltonianPairing

#print axioms CannasHarness.Chapter28ActualMarkedHamiltonianPairing.actualNativeQuadratic_hasFDerivAt_zero
#print axioms CannasHarness.Chapter28ActualMarkedHamiltonianPairing.actualMarkedChart_nativeAngularJet
#print axioms CannasHarness.Chapter28ActualMarkedHamiltonianPairing.actualMarkedChart_hamiltonianPairing_at_center
#print axioms RawActualMarkedHamiltonianPairing.actual_nonzero_quadratic_and_free_center_jet

