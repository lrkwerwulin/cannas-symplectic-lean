import CannasHarness.HW20ActualRowGrassmannGraphCenterForm
import CannasHarness.HW20ActualRowGrassmannColumnAtlasReal

/-! Exact sign of the existing descended HW20(1) form at every true
canonical adjoint-column graph chart center, computed using the
original real quotient differential and the actual coordinate switch.
Only the coefficient is re-expressed; there is no new form or
Kähler/compatibility claim away from the centers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterForm

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphCenterForm
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlasReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => ActualRowGraphColumnModel ι κ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

/-- The coefficient is the original descended pointwise tensor
with the actual column chart inverse into the original real atlas. -/
def actualRowColumnFormInChart (s : ActualRowColumnAtlasSpec ι κ) : V → V [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x ↦ (actualRowQuotientPointwiseTwoForm ((actualRowColumnGraphChart s).symm x)).compContinuousLinearMap
    (mfderiv IV IW ((actualRowColumnGraphChart s).symm : V → Q) x)

theorem actualRowColumnGraphChart_inverse_zero (s : ActualRowColumnAtlasSpec ι κ) :
    (actualRowColumnGraphChart s).symm (0 : V) = actualRowOrbitProject s.center := by
  let L := (actualRowGraphAdjointRealEquiv ι κ).symm
  change (actualRowGrassmannLocalGraphChart s.graph).symm (L 0) = _
  rw [map_zero,actualRowLocalGraphChart_inverse_zero]

/-- In the old tangent model, the actual column inverse has exactly
the row chart's inverse jet composed with the real adjoint. -/
theorem actualRowColumnGraphChart_inverse_center_mfderiv (s : ActualRowColumnAtlasSpec ι κ) :
    mfderiv IV IW ((actualRowColumnGraphChart s).symm : V → Q) 0 =
      (mfderiv IW IW ((actualRowGrassmannLocalGraphChart s.graph).symm : W → Q) 0).comp
        (actualRowGraphAdjointRealEquiv ι κ).symm.toContinuousLinearMap := by
  let G := actualRowGrassmannLocalGraphChart s.graph
  let L := (actualRowGraphAdjointRealEquiv ι κ).symm
  have hz : L 0 = 0 := map_zero _
  have hG : MDifferentiableAt IW IW G.symm (L 0) := by
    rw [hz]
    exact ((actualRowGrassmannLocalGraphChart_inverse_smooth s.graph).contMDiffAt
      (G.open_target.mem_nhds (actualRowGrassmannLocalGraphChart_center s.graph).2.2)).mdifferentiableAt
      (by simp)
  have hL : HasMFDerivAt IV IW (L : V → W) 0 L.toContinuousLinearMap :=
    L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  change mfderiv IV IW (G.symm ∘ L) 0 = (mfderiv IW IW (G.symm : W → Q) 0).comp L.toContinuousLinearMap
  rw [mfderiv_comp _ hG hL.mdifferentiableAt,hz,hL.mfderiv]

/-- At the center the two coefficient conventions are related by
literal adjoint in both slots of the same reduced form. -/
theorem actualRowColumnFormInChart_center_adjoint (s : ActualRowColumnAtlasSpec ι κ) (U V' : V) :
    actualRowColumnFormInChart s 0 ![U,V'] =
      actualRowQuotientFormInChart (actualRowGrassmannLocalGraphChart s.graph) 0 ![Uᴴ,V'ᴴ] := by
  rw [actualRowColumnFormInChart,actualRowColumnGraphChart_inverse_center_mfderiv,
    actualRowQuotientFormInChart,actualRowColumnGraphChart_inverse_zero,actualRowLocalGraphChart_inverse_zero,
    nativeRowTwoForm_comp_eval,nativeRowTwoForm_comp_eval]
  let D : W →L[ℝ] W := mfderiv IW IW ((actualRowGrassmannLocalGraphChart s.graph).symm : W → Q) 0
  let L : V →L[ℝ] W := (actualRowGraphAdjointRealEquiv ι κ).symm.toContinuousLinearMap
  let F := actualRowQuotientPointwiseTwoForm (actualRowOrbitProject s.center)
  change F ![(D.comp L) U,(D.comp L) V'] = F ![D Uᴴ,D V'ᴴ]
  rfl

omit [DecidableEq ι] in
private theorem rectangularStandardForm_adjoint_reverse (U V' : V) :
    actualRectangularStandardForm ι Jidx ![Uᴴ,V'ᴴ] =
      -actualRectangularStandardForm Jidx ι ![U,V'] := by
  rw [actualRectangularStandardForm_trace,actualRectangularStandardForm_trace,
    Matrix.conjTranspose_conjTranspose]
  have hTrace : Matrix.trace (V'ᴴ * U) = star (Matrix.trace (V' * Uᴴ)) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm V'ᴴ U]
  rw [hTrace,Complex.star_def,Complex.conj_im]

/-- Exact negative of the positive Euclidean convention when the
actual graph coordinate is the literal column L=Kᴴ. -/
theorem actualRowColumnFormInChart_center (s : ActualRowColumnAtlasSpec ι κ) (U V' : V) :
    actualRowColumnFormInChart s 0 ![U,V'] =
      -actualRectangularStandardForm Jidx ι ![U,V'] := by
  rw [actualRowColumnFormInChart_center_adjoint,actualRowLocalGraphForm_center]
  exact rectangularStandardForm_adjoint_reverse U V'

theorem actualRowColumnFormInChart_center_eq (s : ActualRowColumnAtlasSpec ι κ) :
    actualRowColumnFormInChart s 0 = -actualRectangularStandardForm Jidx ι := by
  apply nativeRowTwoForm_ext
  intro U V'
  exact actualRowColumnFormInChart_center s U V'

theorem actualRowColumnFormInChart_center_self_phase (s : ActualRowColumnAtlasSpec ι κ) (U : V) :
    actualRowColumnFormInChart s 0 ![U,Complex.I • U] =
      -(∑ i : ι, ∑ j : Jidx, Complex.normSq (U j i)) := by
  rw [actualRowColumnFormInChart_center,actualRectangularStandardForm_self_phase]

theorem actualRowColumnFormInChart_center_self_phase_neg (s : ActualRowColumnAtlasSpec ι κ)
    (U : V) (hU : U ≠ 0) :
    actualRowColumnFormInChart s 0 ![U,Complex.I • U] < 0 := by
  rw [actualRowColumnFormInChart_center]
  have hn : 0 ≤ actualRectangularStandardForm Jidx ι ![U,Complex.I • U] := by
    rw [actualRectangularStandardForm_self_phase]
    exact Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Complex.normSq_nonneg _))
  have he : actualRectangularStandardForm Jidx ι ![U,Complex.I • U] ≠ 0 :=
    mt (actualRectangularStandardForm_self_phase_eq_zero_iff U).mp hU
  exact neg_neg_of_pos (lt_of_le_of_ne hn he.symm)

#print axioms actualRowColumnFormInChart
#print axioms actualRowColumnGraphChart_inverse_zero
#print axioms actualRowColumnGraphChart_inverse_center_mfderiv
#print axioms actualRowColumnFormInChart_center_adjoint
#print axioms actualRowColumnFormInChart_center
#print axioms actualRowColumnFormInChart_center_eq
#print axioms actualRowColumnFormInChart_center_self_phase
#print axioms actualRowColumnFormInChart_center_self_phase_neg
end CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterForm
