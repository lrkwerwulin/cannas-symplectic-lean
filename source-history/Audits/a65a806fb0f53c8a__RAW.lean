import CannasHarness.Chapter26ActualUIdentityNormalChart

namespace CannasHarness.Smooth.Ch26FullUnitary.RAWIdentity

open Matrix
open scoped Matrix.Norms.Operator ContDiff
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "S" => (skewAdjoint.submodule ℝ Mat)
local notation "K" => URealSkew n

theorem literal_unitary_condition (A : Mat) : (uNormalPhi A)ᴴ = -uNormalPhi A ↔ Aᴴ*A = 1 :=
  (uNormalPhi_mem_iff A).trans Matrix.mem_unitaryGroup_iff'

theorem literal_actual_unitary_identity_chart :
    ∃ e : OpenPartialHomeomorph G K,
      (1:G) ∈ e.source ∧ e (1:G) = 0 ∧
      (0:K) ∈ e.target ∧ e.symm (0:K) = 1 ∧
      ContDiffOn ℝ ∞ (fun X : K => (e.symm X).val) e.target ∧
      HasFDerivAt (fun X : K => (e.symm X).val) (skewAdjoint.submodule ℝ Mat).subtypeL (0:K) :=
  ⟨actualUIdentityNormalChart,actualUIdentityNormalChart_one.1,actualUIdentityNormalChart_one.2,
    actualUIdentityNormalChart_zero.1,actualUIdentityNormalChart_zero.2,
    actualUIdentityNormalChart_inverse_contDiffOn,actualUIdentityNormalChart_inverse_hasFDerivAt_zero⟩

#print axioms literal_unitary_condition
#print axioms literal_actual_unitary_identity_chart

end
end CannasHarness.Smooth.Ch26FullUnitary.RAWIdentity
