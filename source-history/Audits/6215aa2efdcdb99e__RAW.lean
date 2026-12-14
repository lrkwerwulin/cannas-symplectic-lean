import CannasHarness.HW23RecoverHomogeneousOne

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
open scoped Manifold ContDiff
open CannasHarness.HW23

namespace CannasHarness.HW23.RawInvariantOneD
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)

theorem degree_one_original_input_and_invariant_output
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun p : M => z • p))
    (a : formDegree IM M (invariantForms IM M) 1) :
    (∀ p : M, ι ℝ (recoveredCovector M a p).toLinearMap = a.val.val p) ∧
      ContMDiff (IM).tangent 𝓘(ℝ,ℝ) ∞
        (fun u : TangentBundle IM M => recoveredCovector M a u.1 u.2) ∧
      ∀ (p : M) (z : Circle),
        ExteriorAlgebra.map (mfderiv IM IM (fun q : M => z • q) p).toLinearMap.dualMap
            (dOneNativeAt M (recoveredCovector M a) (z • p)) =
              dOneNativeAt M (recoveredCovector M a) p ∧
        dOneNativeAt M (recoveredCovector M a) p ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TangentSpace IM p)) := by
  refine ⟨fun p => congrFun (recoveredCovector_represents M a) p,
    recoveredCovector_smooth M a,fun p z => ?_⟩
  exact ⟨(exteriorDerivativeOnInvariantOne M hR a).val.property.2 z p,
    (exteriorDerivativeOnInvariantOne M hR a).property p⟩

#print axioms degree_one_original_input_and_invariant_output
end CannasHarness.HW23.RawInvariantOneD
