import CannasHarness.HW20ActualRowGrassmannIntrinsicJ
import CannasHarness.HW20ActualRowGrassmannColumnCenterForm

/-! Intrinsic pointwise compatibility of the same original reduced
form with the tangent J from the actual installed column atlas. The
old sign has negative phase; its negative has positive phase. No
pre-existing canonical metric/form equality or Kähler packaging. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJForm

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterForm
open CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

/-- Every actual quotient point is the zero of a true column chart
based at an actual original physical row representative. -/
theorem actualRowColumnCenteredChart_exists (q : Q) :
    ∃ s : ActualRowColumnAtlasSpec ι κ,
      q = actualRowOrbitProject s.center ∧ q ∈ (actualRowColumnGraphChart s).source ∧
        actualRowColumnGraphChart s q = 0 := by
  obtain ⟨A,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  obtain ⟨v⟩ := actualRowGraphCoordinateInverse_nonempty w
  obtain ⟨hS,h0,_⟩ := actualRowGrassmannLocalGraphChart_center v
  refine ⟨⟨A,d,e,w,v⟩,rfl,hS,?_⟩
  change (actualRowGrassmannLocalGraphChart v (actualRowOrbitProject A))ᴴ = 0
  rw [h0,Matrix.conjTranspose_zero]

private theorem columnCenter_form_eval (s : ActualRowColumnAtlasSpec ι κ) {q : Q}
    (hq : q = actualRowOrbitProject s.center) (h0 : actualRowColumnGraphChart s q = 0)
    (U V' : V) :
    actualRowQuotientPointwiseTwoForm q
        ![actualColumnChartInverseTangent s q U,actualColumnChartInverseTangent s q V'] =
      -actualRectangularStandardForm Jidx ι ![U,V'] := by
  subst q
  unfold actualColumnChartInverseTangent
  rw [h0]
  simpa only [actualRowColumnFormInChart,actualRowColumnGraphChart_inverse_zero,nativeRowTwoForm_comp_eval]
    using actualRowColumnFormInChart_center s U V'

omit [DecidableEq ι] in
private theorem column_standardForm_i_both (U V' : V) :
    actualRectangularStandardForm Jidx ι ![Complex.I • U,Complex.I • V'] =
      actualRectangularStandardForm Jidx ι ![U,V'] := by
  rw [actualRectangularStandardForm_coordinates,actualRectangularStandardForm_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (Complex.I * U j i).re * (Complex.I * V' j i).im -
      (Complex.I * V' j i).re * (Complex.I * U j i).im =
    (U j i).re * (V' j i).im - (V' j i).re * (U j i).im
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub,zero_add]
  ring

/-- J is intrinsic to the installed column atlas, and the actual
original reduced form is pointwise J-invariant on the same quotient. -/
theorem actualRowQuotientForm_intrinsicJ_invariant (q : Q) (u v : W) :
    actualRowQuotientPointwiseTwoForm q ![actualRowIntrinsicJ q u,actualRowIntrinsicJ q v] =
      actualRowQuotientPointwiseTwoForm q ![u,v] := by
  obtain ⟨s,hq,hs,h0⟩ := actualRowColumnCenteredChart_exists q
  let T := actualColumnChartTangent s q
  let D := actualColumnChartInverseTangent s q
  let U := T u
  let V' := T v
  have hu : D U = u := actualColumnChartTangent_leftInv s hs u
  have hv : D V' = v := actualColumnChartTangent_leftInv s hs v
  have hJu : actualRowIntrinsicJ q u = D (Complex.I • U) := by
    rw [actualRowIntrinsicJ_eq_chart s hs]
    exact actualColumnChartJ_apply s q u
  have hJv : actualRowIntrinsicJ q v = D (Complex.I • V') := by
    rw [actualRowIntrinsicJ_eq_chart s hs]
    exact actualColumnChartJ_apply s q v
  calc
    _ = actualRowQuotientPointwiseTwoForm q ![D (Complex.I • U),D (Complex.I • V')] := by rw [hJu,hJv]
    _ = -actualRectangularStandardForm Jidx ι ![Complex.I • U,Complex.I • V'] :=
      columnCenter_form_eval s hq h0 _ _
    _ = -actualRectangularStandardForm Jidx ι ![U,V'] :=
      congrArg Neg.neg (column_standardForm_i_both U V')
    _ = actualRowQuotientPointwiseTwoForm q ![D U,D V'] := (columnCenter_form_eval s hq h0 U V').symm
    _ = _ := by rw [hu,hv]

/-- The unchanged signed form has strictly negative phase with
the actual intrinsic J whenever the tangent is nonzero. -/
theorem actualRowQuotientForm_intrinsicJ_phase_neg (q : Q) (u : W) (hu : u ≠ 0) :
    actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q u] < 0 := by
  obtain ⟨s,hq,hs,h0⟩ := actualRowColumnCenteredChart_exists q
  let T := actualColumnChartTangent s q
  let D := actualColumnChartInverseTangent s q
  let U := T u
  have hDu : D U = u := actualColumnChartTangent_leftInv s hs u
  have hU : U ≠ 0 := by
    intro h
    apply hu
    exact (actualColumnChartTangent_leftInv s hs).injective (h.trans (map_zero T).symm)
  have hJu : actualRowIntrinsicJ q u = D (Complex.I • U) := by
    rw [actualRowIntrinsicJ_eq_chart s hs]
    exact actualColumnChartJ_apply s q u
  have hValue : actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q u] =
      -actualRectangularStandardForm Jidx ι ![U,Complex.I • U] := by
    rw [hJu]
    have h := columnCenter_form_eval s hq h0 U (Complex.I • U)
    change actualRowQuotientPointwiseTwoForm q ![D U,D (Complex.I • U)] = _ at h
    rwa [hDu] at h
  rw [hValue]
  have h := actualRowColumnFormInChart_center_self_phase_neg s U hU
  rwa [actualRowColumnFormInChart_center] at h

/-- Separately: the negative of the original field has positive
phase for the existing intrinsic J, with no identification with a
predetermined metric or form on another carrier. -/
theorem actualRowQuotientNegForm_intrinsicJ_phase_pos (q : Q) (u : W) (hu : u ≠ 0) :
    0 < (-actualRowQuotientPointwiseTwoForm q) ![u,actualRowIntrinsicJ q u] := by
  change 0 < -(actualRowQuotientPointwiseTwoForm q ![u,actualRowIntrinsicJ q u])
  exact neg_pos.mpr (actualRowQuotientForm_intrinsicJ_phase_neg q u hu)

#print axioms actualRowColumnCenteredChart_exists
#print axioms actualRowQuotientForm_intrinsicJ_invariant
#print axioms actualRowQuotientForm_intrinsicJ_phase_neg
#print axioms actualRowQuotientNegForm_intrinsicJ_phase_pos
end CannasHarness.Smooth.HW20ActualRowGrassmannIntrinsicJForm
