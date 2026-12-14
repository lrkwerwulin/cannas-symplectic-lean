import CannasHarness.Chapter16ActualProjectiveInverseTangent

/-! The exact global real alternating tangent field has, in each genuine
inverse pivot chart, the literal original smooth normalized affine form.
This is a norm-smooth chart readout, not a stock total-space structure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section

open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

local notation "Affine" => (V [⋀^Fin 2]→L[ℝ] ℝ)

def hw12ActualProjectiveInversePivotReadout (F : (q : Q) → TangentSpace IR q [⋀^Fin 2]→L[ℝ] ℝ) (i : H) (z : V) : Affine :=
  (F ((ordinaryStdChart i).symm z)).compContinuousLinearMap
    (mfderiv IR IR ((ordinaryStdChart i).symm : V → Q) z)

theorem hw12ActualProjective_inverse_readout_recovers_field (F : (q : Q) → TangentSpace IR q [⋀^Fin 2]→L[ℝ] ℝ) (i : H)
    (q : Q) (hq : q ∈ (ordinaryStdChart i).source) :
    (hw12ActualProjectiveInversePivotReadout F i (ordinaryStdChart i q)).compContinuousLinearMap
      (mfderiv IR IR (ordinaryStdChart i : Q → V) q) = F q := by
  unfold hw12ActualProjectiveInversePivotReadout
  ext v
  change F ((ordinaryStdChart i).symm (ordinaryStdChart i q))
      (fun k => ((mfderiv IR IR ((ordinaryStdChart i).symm : V → Q) (ordinaryStdChart i q)).comp
        (mfderiv IR IR (ordinaryStdChart i : Q → V) q)) (v k)) = F q v
  have ht : (fun k => ((mfderiv IR IR ((ordinaryStdChart i).symm : V → Q)
      (ordinaryStdChart i q)).comp (mfderiv IR IR (ordinaryStdChart i : Q → V) q)) (v k)) = v :=
    funext (fun k => DFunLike.congr_fun
      (hw12ActualProjectivePivot_inverse_comp_forward_mfderiv i q hq) (v k))
  rw [ht]
  exact congrArg (fun y : Q => F y v) ((ordinaryStdChart i).left_inv hq)

theorem hw12ActualProjective_global_FS_inverse_pivot_readout (i : H) (z : V) :
    hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i z =
      hw12ActualAmbientFS z := by
  let e := ordinaryStdChart i
  have hz : z ∈ e.target := by rw [ordinaryStdChart_target i]; exact mem_univ z
  unfold hw12ActualProjectiveInversePivotReadout
  rw [hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot i (e.symm z) (e.map_target hz)]
  unfold hw12ProjectiveFSPivotPairing
  ext v
  change hw12ActualAmbientFS (e (e.symm z))
      (fun k => ((mfderiv IR IR (e : Q → V) (e.symm z)).comp
        (mfderiv IR IR (e.symm : V → Q) z)) (v k)) = hw12ActualAmbientFS z v
  have hd : (mfderiv IR IR (e : Q → V) (e.symm z)).comp
      (mfderiv IR IR (e.symm : V → Q) z) = ContinuousLinearMap.id ℝ (TangentSpace IR z) :=
    hw12ActualProjectivePivot_forward_comp_inverse_mfderiv i z
  have ht : (fun k => ((mfderiv IR IR (e : Q → V) (e.symm z)).comp
      (mfderiv IR IR (e.symm : V → Q) z)) (v k)) = v :=
    funext (fun k => DFunLike.congr_fun hd (v k))
  rw [ht]
  exact congrArg (fun y : V => hw12ActualAmbientFS y v) (e.right_inv hz)

theorem hw12ActualProjective_global_FS_smooth_inverse_pivot (i : H) :
    ContDiff ℝ ∞
      (hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i) := by
  have he : hw12ActualProjectiveInversePivotReadout (hw12ActualProjectiveGlobalPointwiseFS n) i =
      (hw12ActualAmbientFS (n := n)) :=
    funext (hw12ActualProjective_global_FS_inverse_pivot_readout i)
  rw [he]
  exact hw12ActualAmbientFS_smooth

/-- Smooth in the normed alternating-map carrier of every genuinely
inverted atlas chart, with no supplied coordinate field. -/
def hw12ActualProjectiveChartwiseSmoothTwo (F : (q : Q) → TangentSpace IR q [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ i : H, ContDiff ℝ ∞ (hw12ActualProjectiveInversePivotReadout F i)

variable (n) in
theorem hw12ActualProjective_global_FS_chartwise_smooth :
    hw12ActualProjectiveChartwiseSmoothTwo (hw12ActualProjectiveGlobalPointwiseFS n) :=
  hw12ActualProjective_global_FS_smooth_inverse_pivot

theorem hw12ActualProjective_inverse_pivot_characterizes_FS (F : (q : Q) → TangentSpace IR q [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ i z, hw12ActualProjectiveInversePivotReadout F i z = hw12ActualAmbientFS z) :
    F = hw12ActualProjectiveGlobalPointwiseFS n := by
  funext q
  obtain ⟨i, hi⟩ := ordinaryStdChart_covers q
  rw [← hw12ActualProjective_inverse_readout_recovers_field F i q hi,
    ← hw12ActualProjective_inverse_readout_recovers_field
      (hw12ActualProjectiveGlobalPointwiseFS n) i q hi,
    h i, hw12ActualProjective_global_FS_inverse_pivot_readout]

#print axioms hw12ActualProjectiveInversePivotReadout
#print axioms hw12ActualProjective_inverse_readout_recovers_field
#print axioms hw12ActualProjective_global_FS_inverse_pivot_readout
#print axioms hw12ActualProjective_global_FS_smooth_inverse_pivot
#print axioms hw12ActualProjectiveChartwiseSmoothTwo
#print axioms hw12ActualProjective_global_FS_chartwise_smooth
#print axioms hw12ActualProjective_inverse_pivot_characterizes_FS

end CannasHarness.Ch16HW12Log
