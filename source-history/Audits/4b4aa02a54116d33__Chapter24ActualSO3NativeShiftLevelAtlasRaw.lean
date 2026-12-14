import CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3NativeShiftLevelAtlas

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftLevelAtlas

theorem literal_actual_shifted_zero_has_native_five_dimensional_atlas_at_every_point
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 5)) (ActualShiftedZero x),
      letI := C
      IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin 5))) ∞ (ActualShiftedZero x) ∧
      ∀ z : ActualShiftedZero x,
        ∃ P : ActualShiftLevelSliceSpec A,
          chartAt (EuclideanSpace ℝ (Fin 5)) z = actualShiftLevelChart P ∧
          z.val ∈ P.normal.source ∧
          (∀ u ∈ (actualShiftLevelChart P).target,
            ((actualShiftLevelChart P).symm u).val =
              P.inc ((actualShiftLevelModelEquiv P).symm u)) := by
  refine ⟨actualShiftLevelChartedSpace A,actualShiftLevel_isManifold A,?_⟩
  intro z
  let P := actualShiftLevelSliceAt A z
  exact ⟨P,actualShiftLevel_chartAt A z,P.center_mem,actualShiftLevelChart_symm_value P⟩

theorem literal_transition_on_full_actual_subtype_chart_overlap
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (P Q : ActualShiftLevelSliceSpec A) :
    (actualShiftLevelChart P).source = Subtype.val ⁻¹' P.normal.source ∧
    ContDiffOn ℝ ∞ ((actualShiftLevelChart P).symm.trans (actualShiftLevelChart Q))
      ((actualShiftLevelChart P).symm.trans (actualShiftLevelChart Q)).source :=
  ⟨actualShiftLevelChart_source P,actualShiftLevelChart_transition_smooth P Q⟩

#print axioms literal_actual_shifted_zero_has_native_five_dimensional_atlas_at_every_point
#print axioms literal_transition_on_full_actual_subtype_chart_overlap

end AuditCannasCh24ActualSO3NativeShiftLevelAtlas
