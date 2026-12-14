import CannasHarness.Chapter16ActualAmbientFSClosed
import CannasHarness.Chapter16ActualProjectiveFSSmoothChart

/-! On every actual pivot chart, the signed real exterior of the genuine
inverse-chart readout of the same global pointwise field is literally zero.
The local potential itself is not asserted to glue. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section

open Set Function ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem hw12ActualProjective_global_FS_literal_local_potential (i : H) :
    hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i =
      fun z => (1/4 : ℝ) • alternatizeUncurryFin
        (fderiv ℝ (hw12ActualPotentialOne (hw12OriginalAffinePotential (n := n))) z) :=
  funext (hw12ActualProjective_global_FS_inverse_pivot_readout i)

theorem hw12ActualProjective_global_FS_inverse_pivot_d_zero (i : H) (z : V) :
    hw12ActualChartDTwo
      (hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i) z = 0 := by
  have he : hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i =
      (hw12ActualAmbientFS (n := n)) :=
    funext (hw12ActualProjective_global_FS_inverse_pivot_readout i)
  rw [he]
  exact hw12ActualAmbientFS_chart_d_zero z

/-- The literal signed exterior of each genuine continuous alternating chart readout
vanishes. This predicate does not use a stock total space of forms. -/
def hw12ActualProjectiveChartwiseClosedTwo
    (F : (q : Q) → TangentSpace IR q [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (i : H) (z : V), hw12ActualChartDTwo (hw12ActualProjectiveInversePivotReadout F i) z = 0

variable (n) in
theorem hw12ActualProjective_global_FS_chartwise_closed :
    hw12ActualProjectiveChartwiseClosedTwo (hw12ActualProjectiveGlobalPointwiseFS n) :=
  hw12ActualProjective_global_FS_inverse_pivot_d_zero

variable (n) in
theorem hw12ActualProjective_global_FS_chartwise_smooth_and_closed :
    hw12ActualProjectiveChartwiseSmoothTwo (hw12ActualProjectiveGlobalPointwiseFS n) ∧
      hw12ActualProjectiveChartwiseClosedTwo (hw12ActualProjectiveGlobalPointwiseFS n) :=
  ⟨hw12ActualProjective_global_FS_chartwise_smooth n, hw12ActualProjective_global_FS_chartwise_closed n⟩

#print axioms hw12ActualProjective_global_FS_literal_local_potential
#print axioms hw12ActualProjective_global_FS_inverse_pivot_d_zero
#print axioms hw12ActualProjectiveChartwiseClosedTwo
#print axioms hw12ActualProjective_global_FS_chartwise_closed
#print axioms hw12ActualProjective_global_FS_chartwise_smooth_and_closed

end CannasHarness.Ch16HW12Log
