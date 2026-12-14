import CannasHarness.HW23OriginalClosedRealCoeffDegrees

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

theorem raw_original_closed_cartan_actual_real_and_imag_recurrence
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    (q : Cartan) (hq : actualCartanDifferential M h q = 0) (j : ℕ) :
    (actualCartanOrdinary M h (hw23ActualCoeffWith (j+1) Complex.reLm q) =
      actualCartanContraction M h (hw23ActualCoeffWith j Complex.reLm q)) ∧
    (actualCartanOrdinary M h (hw23ActualCoeffWith (j+1) Complex.imLm q) =
      actualCartanContraction M h (hw23ActualCoeffWith j Complex.imLm q)) :=
  ⟨hw23ActualClosedCartan_realCoeff_d_succ h Complex.reLm q hq j,
   hw23ActualClosedCartan_realCoeff_d_succ h Complex.imLm q hq j⟩

theorem raw_original_closed_even_zeroth_edge
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    (q : Cartan) (hq : actualCartanDifferential M h q = 0)
    (hg : q ∈ totalDegree IM M 0) :
    (actualCartanOrdinary M h (hw23ActualCoeffWith 0 Complex.reLm q) = 0) ∧
    (actualCartanContraction M h (hw23ActualCoeffWith 0 Complex.reLm q) = 0) ∧
    (∀ j : ℕ, 0 < j → hw23ActualCoeffWith j Complex.imLm q = 0) := by
  refine ⟨hw23ActualClosedCartan_realCoeff_d_zero h Complex.reLm q hq,
    hw23ActualCartan_even_last_realCoeff_insert_zero h 0 Complex.reLm hg,?_⟩
  intro j hj
  exact hw23ActualCartan_realCoeff_of_exponent_outside Complex.imLm hg (by omega)

#print axioms raw_original_closed_cartan_actual_real_and_imag_recurrence
#print axioms raw_original_closed_even_zeroth_edge
end CannasHarness.HW23
