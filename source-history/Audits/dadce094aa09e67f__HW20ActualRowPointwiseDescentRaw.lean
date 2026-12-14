import CannasHarness.HW20ActualRowPointwiseDescent

/-! Literal stock class map pullback and actual pointwise
nondegeneracy; no smooth or closed form claim in this packet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowPointwiseDescent

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "E" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ

theorem raw_HW20_actual_class_pullback_bundled (A : Z) :
    letI := actualRowOrbitMulAction ι κ
    letI := actualRowLevelChartedSpace ι κ
    letI := actualRowOrbitChartedSpace ι κ
    let π := @Quotient.mk' Z (MulAction.orbitRel (Matrix.unitaryGroup ι ℂ) Z)
    let D : M →L[ℝ] E := mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,E)) π A
    (actualRowQuotientPointwiseTwoForm (π A)).compContinuousLinearMap D =
      actualRowRestrictedTwoForm A :=
  actualRowQuotientPointwiseTwoForm_pullback A

theorem raw_HW20_actual_native_quotient_tangent_nondegenerate (q : Q) (v : E)
    (h : ∀ w : E, actualRowQuotientPointwiseTwoForm q ![v,w] = 0) : v = 0 :=
  actualRowQuotientPointwiseTwoForm_nondegenerate q v h

#print axioms raw_HW20_actual_class_pullback_bundled
#print axioms raw_HW20_actual_native_quotient_tangent_nondegenerate
end CannasHarness.Audit.HW20ActualRowPointwiseDescent
