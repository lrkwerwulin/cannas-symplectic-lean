import CannasHarness.HW20ActualRowRestrictedRadical

/-! Exact source-facing sign normalization and actual zero-contraction
kernel on the literal native HW20(1) row level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Audit.HW20ActualRowRestrictedRadical

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedRadical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "R" => Matrix ι κ ℂ
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "E" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ

theorem raw_HW20_same_signed_ambient_form_native_pullback (A : Z) (u v : M) :
    letI := actualRowLevelChartedSpace ι κ
    let D : M →L[ℝ] R := mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,R)) (Subtype.val : Z → R) A
    actualRowRestrictedTwoForm A ![u,v] = (Matrix.trace (D v * (D u)ᴴ)).im :=
  actualRowRestrictedTwoForm_trace A u v

theorem raw_HW20_actual_restricted_radical_exact_class_kernel (A : Z) :
    letI := actualRowOrbitMulAction ι κ
    letI := actualRowLevelChartedSpace ι κ
    letI := actualRowOrbitChartedSpace ι κ
    let D : M →L[ℝ] E := mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,E))
      (@Quotient.mk' Z (MulAction.orbitRel (Matrix.unitaryGroup ι ℂ) Z)) A
    ({v : M | ∀ w : M, actualRowRestrictedTwoForm A ![v,w] = 0} : Set M) = (↑D.ker : Set M) :=
  actualRowRestrictedRadical_quotient A

#print axioms raw_HW20_same_signed_ambient_form_native_pullback
#print axioms raw_HW20_actual_restricted_radical_exact_class_kernel
end CannasHarness.Audit.HW20ActualRowRestrictedRadical
