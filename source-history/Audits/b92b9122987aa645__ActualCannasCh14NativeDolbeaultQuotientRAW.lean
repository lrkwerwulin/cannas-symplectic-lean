import CannasHarness.Chapter14ActualNativeDolbeaultQuotient

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1080000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace ActualCannasCh14NativeDolbeaultQuotientRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem actual_exact_original_cycle_image (p q : ℕ) :
    (cxActualNativeDolbeaultDifferential E M p q).range ≤
      (cxActualNativeDolbeaultDifferential E M p (q+1)).ker :=
  cx_actual_native_dolbeault_boundaries_le_cycles E M p (q+1)

theorem actual_real_quotient_denominator_in_kernel (p q : ℕ) :
    (cxActualNativeDolbeaultBoundariesInCycles E M p (q+1)).map
      (cxActualNativeDolbeaultDifferential E M p (q+1)).ker.subtype =
      (cxActualNativeDolbeaultDifferential E M p q).range :=
  cx_actual_native_dolbeault_denominator_maps_to_exact_boundaries E M p (q+1)

theorem actual_representative_comparison (p q : ℕ)
    (u v : (cxActualNativeDolbeaultDifferential E M p (q+1)).ker) :
    cxActualNativeDolbeaultClass E M p (q+1) u = cxActualNativeDolbeaultClass E M p (q+1) v ↔
      ∃ w : cxActualNativeSmoothBidegree E M p q,
        cxActualNativeDolbeaultDifferential E M p q w = u.val - v.val :=
  cx_actual_native_dolbeault_succ_class_eq_iff E M u v

theorem actual_positive_degree_zero_iff_image (p q : ℕ)
    (u : (cxActualNativeDolbeaultDifferential E M p (q+1)).ker) :
    cxActualNativeDolbeaultClass E M p (q+1) u = 0 ↔
      ∃ w : cxActualNativeSmoothBidegree E M p q,
        cxActualNativeDolbeaultDifferential E M p q w = u.val :=
  cx_actual_native_dolbeault_succ_class_zero_iff E M u

theorem actual_zero_degree_zero_criterion (p : ℕ)
    (u : (cxActualNativeDolbeaultDifferential E M p 0).ker) :
    cxActualNativeDolbeaultClass E M p 0 u = 0 ↔ u.val = 0 :=
  cx_actual_native_dolbeault_zero_degree_class_zero_iff E M u

end

#print axioms actual_exact_original_cycle_image
#print axioms actual_real_quotient_denominator_in_kernel
#print axioms actual_representative_comparison
#print axioms actual_positive_degree_zero_iff_image
#print axioms actual_zero_degree_zero_criterion

end ActualCannasCh14NativeDolbeaultQuotientRAW
