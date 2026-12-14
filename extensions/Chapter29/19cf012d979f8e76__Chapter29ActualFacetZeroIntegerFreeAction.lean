import CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
import CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
import Mathlib.GroupTheory.GroupAction.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetZeroIntegerFreeAction
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetKernelIntegralCharacters

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Q(" x ")" => facetPhysicalMomentAtZero A x

/-- Fixing the actual original zero point forces the phase to be
1 on every nonzero slot, hence on every nonactive original facet. -/
theorem facetKernelRotation_fixed_trivial_off_actual_active
    (z : facetLevel A) (g : Kernel) (hFix : facetLevelRotation A g.val z = z)
    (i : ↥A.indices) (hi : Q(z) (realRow (A.rows i.val)) ≠ A.bounds i.val) :
    g.val i = 1 := by
  have hn : z.val i ≠ 0 := fun hz ↦ hi
    ((facetFeasibleGraph_zero_coordinate A z.val (Q(z)) (facetPhysicalMomentAtZero_graph A z) i).mp hz)
  have hG := congrFun (congrArg Subtype.val hFix) i
  change (g.val i : ℂ) * z.val i = z.val i at hG
  apply Circle.coe_injective
  change (g.val i : ℂ) = 1
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using hG

variable (hP : IsCompact P) (hV : FacetVertexActiveIntegerReadouts A)
include hP hV

/-- The actual original kernel acts freely at every literal zero.
All pointwise integer readouts are derived from the complete active
families of the true extreme vertices of the same carrier. -/
theorem facetKernelRotation_fixed_eq_one (z : facetLevel A) (g : Kernel)
    (hFix : facetLevelRotation A g.val z = z) : g = 1 := by
  have hQ := facetPhysicalMomentAtZero_graph A z
  apply facetPhaseKernel_active_supported_eq_one A (Q(z))
    (facetActiveIntegerReadouts_of_vertices A hP hV (Q(z)) hQ.1) g
  exact facetKernelRotation_fixed_trivial_off_actual_active A z g hFix

theorem facetKernelLevel_smul_eq_self_imp_eq_one (z : facetLevel A) (g : Kernel) :
    letI := facetKernelAction A
    g • z = z → g = 1 :=
  facetKernelRotation_fixed_eq_one A hP hV z g

theorem facetKernelLevel_stabilizer_eq_bot (z : facetLevel A) :
    letI := facetKernelAction A
    MulAction.stabilizer Kernel z = ⊥ := by
  letI := facetKernelAction A
  apply le_antisymm ?_ bot_le
  intro g hg
  change g = 1
  exact facetKernelLevel_smul_eq_self_imp_eq_one A hP hV z g hg

/-- The original algebraic action itself is free, in the native
cancellation interface. This is not only identity-component or
positive-radius freeness and requires no atlas on the group. -/
theorem facetKernelLevel_isCancelSMul :
    letI := facetKernelAction A
    IsCancelSMul Kernel (facetLevel A) := by
  letI := facetKernelAction A
  exact isCancelSMul_iff_stabilizer_eq_bot.mpr (facetKernelLevel_stabilizer_eq_bot A hP hV)

#print axioms facetKernelRotation_fixed_trivial_off_actual_active
#print axioms facetKernelRotation_fixed_eq_one
#print axioms facetKernelLevel_smul_eq_self_imp_eq_one
#print axioms facetKernelLevel_stabilizer_eq_bot
#print axioms facetKernelLevel_isCancelSMul
end CannasHarness.Chapter29ActualFacetZeroIntegerFreeAction
