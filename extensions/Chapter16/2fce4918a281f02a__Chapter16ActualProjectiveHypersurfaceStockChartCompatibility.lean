import CannasHarness.Chapter16ActualProjectiveHypersurfaceRelativeZeroChart
import CannasHarness.Chapter16ActualProjectiveHypersurfaceParameterOverlap

/-! Match the literal stock transition between two original zero-subtype
charts with the previously verified explicit analytic model transition.
Only their actual source and target matter, not total values off them. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel

@[reducible] local instance instProjectiveZeroStockTransitionAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

namespace NativeRegularProjectiveZeroWindow

variable {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p q : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p) (B : NativeRegularProjectiveZeroWindow P q)
  (hp : p ∈ actualHomogeneousProjectiveZero P) (hq : q ∈ actualHomogeneousProjectiveZero P)
local notation "H" => 𝓘(ℂ,V n)

def localZeroSubtypeStockTransition : OpenPartialHomeomorph (V n) (V n) :=
  (A.localZeroSubtypeChart hp).symm.trans (B.localZeroSubtypeChart hq)

private theorem localZeroSubtypeChart_inverse_val_on_slice {x : V n} (hx : x ∈ A.slice) :
    ((A.localZeroSubtypeChart hp).symm x).val = A.localParam x :=
  congrArg Subtype.val (A.localZeroSubtypeChart_inverse_original_param hp ⟨x,hx⟩)

theorem localZeroSubtypeStockTransition_source :
    (A.localZeroSubtypeStockTransition B hp hq).source = A.localParamOverlap B := by
  rw [localZeroSubtypeStockTransition,OpenPartialHomeomorph.trans_source]
  ext x
  change (x ∈ A.slice ∧ ((A.localZeroSubtypeChart hp).symm x).val ∈ B.localParamAmbientZone) ↔
    (x ∈ A.slice ∧ A.localParam x ∈ B.localParamAmbientZone)
  apply and_congr_right
  intro hx
  rw [A.localZeroSubtypeChart_inverse_val_on_slice hp hx]

theorem localZeroSubtypeStockTransition_eqOnSource :
    A.localZeroSubtypeStockTransition B hp hq ≈ A.localParamBiholomorphicOverlap B := by
  refine ⟨A.localZeroSubtypeStockTransition_source B hp hq,?_⟩
  intro x hx
  rw [A.localZeroSubtypeStockTransition_source B hp hq] at hx
  change (B.chart (((A.localZeroSubtypeChart hp).symm x).val)).1 = (B.chart (A.localParam x)).1
  rw [A.localZeroSubtypeChart_inverse_val_on_slice hp hx.1]

theorem localZeroSubtypeStockTransition_target :
    (A.localZeroSubtypeStockTransition B hp hq).target = B.localParamOverlap A :=
  (A.localZeroSubtypeStockTransition_eqOnSource B hp hq).target_eq

theorem localZeroSubtypeStockTransition_analytic :
    ContDiffOn ℂ ω (A.localZeroSubtypeStockTransition B hp hq : V n → V n)
      (A.localZeroSubtypeStockTransition B hp hq).source ∧
    ContDiffOn ℂ ω ((A.localZeroSubtypeStockTransition B hp hq).symm : V n → V n)
      (A.localZeroSubtypeStockTransition B hp hq).target := by
  have he := A.localZeroSubtypeStockTransition_eqOnSource B hp hq
  have hA := A.localParamBiholomorphicOverlap_analytic B
  constructor
  · have h :
        ContDiffOn ℂ ω (A.localParamBiholomorphicOverlap B : V n → V n)
          (A.localZeroSubtypeStockTransition B hp hq).source := by
      rw [he.source_eq]
      exact hA.1
    exact h.congr he.eqOn
  · have h :
        ContDiffOn ℂ ω ((A.localParamBiholomorphicOverlap B).symm : V n → V n)
          (A.localZeroSubtypeStockTransition B hp hq).target := by
      rw [he.target_eq]
      exact hA.2
    exact h.congr he.symm_eqOn_target

theorem localZeroSubtypeStockTransition_mem_analyticGroupoid :
    A.localZeroSubtypeStockTransition B hp hq ∈ contDiffGroupoid ω H := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simpa only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.preimage_id,Set.range_id,Set.inter_univ] using
      A.localZeroSubtypeStockTransition_analytic B hp hq

#print axioms localZeroSubtypeStockTransition_source
#print axioms localZeroSubtypeStockTransition_eqOnSource
#print axioms localZeroSubtypeStockTransition_target
#print axioms localZeroSubtypeStockTransition_analytic
#print axioms localZeroSubtypeStockTransition_mem_analyticGroupoid
end NativeRegularProjectiveZeroWindow
end CannasHarness.Ch16RegularProjectiveHypersurface
