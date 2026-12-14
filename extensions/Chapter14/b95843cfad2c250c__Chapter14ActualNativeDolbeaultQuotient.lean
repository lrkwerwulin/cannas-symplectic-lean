import CannasHarness.Chapter14ActualNativeDolbeaultKernelImage
import CannasHarness.Chapter14ActualKernelImageQuotientReadout

/-!
# Genuine quotient and representative criteria for the exact native maps

The quotient is the actual submodule quotient of the true kernel by
the verified incoming image in that kernel. Two representatives agree
exactly when their difference is such an image (zero in degree zero).
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {p q : ℕ}

abbrev cxActualNativeDolbeaultCohomology (p q : ℕ) : Type _ :=
  cxActualExactBoundaryQuotient (cxActualNativeDolbeaultCycles E M p q)
    (cxActualNativeDolbeaultBoundaries E M p q)

def cxActualNativeDolbeaultClass (p q : ℕ) :=
  cxActualExactBoundaryClass (cxActualNativeDolbeaultCycles E M p q)
    (cxActualNativeDolbeaultBoundaries E M p q)

theorem cx_actual_native_dolbeault_class_surjective (p q : ℕ) :
    Function.Surjective (cxActualNativeDolbeaultClass E M p q) :=
  cx_actual_exact_boundary_class_surjective (cxActualNativeDolbeaultCycles E M p q)
    (cxActualNativeDolbeaultBoundaries E M p q)

theorem cx_actual_native_dolbeault_class_eq_iff
    (u v : cxActualNativeDolbeaultCycles E M p q) :
    cxActualNativeDolbeaultClass E M p q u = cxActualNativeDolbeaultClass E M p q v ↔
      u.val - v.val ∈ cxActualNativeDolbeaultBoundaries E M p q :=
  cx_actual_exact_boundary_class_eq_iff (cxActualNativeDolbeaultCycles E M p q)
    (cxActualNativeDolbeaultBoundaries E M p q) u v

theorem cx_actual_native_dolbeault_class_zero_iff
    (u : cxActualNativeDolbeaultCycles E M p q) :
    cxActualNativeDolbeaultClass E M p q u = 0 ↔
      u.val ∈ cxActualNativeDolbeaultBoundaries E M p q :=
  cx_actual_exact_boundary_class_zero_iff (cxActualNativeDolbeaultCycles E M p q)
    (cxActualNativeDolbeaultBoundaries E M p q) u

theorem cx_actual_native_dolbeault_succ_class_eq_iff
    (u v : cxActualNativeDolbeaultCycles E M p (q+1)) :
    cxActualNativeDolbeaultClass E M p (q+1) u = cxActualNativeDolbeaultClass E M p (q+1) v ↔
      ∃ h : cxActualNativeSmoothBidegree E M p q,
        cxActualNativeDolbeaultDifferential E M p q h = u.val - v.val :=
  cx_actual_native_dolbeault_class_eq_iff E M u v

theorem cx_actual_native_dolbeault_succ_class_zero_iff
    (u : cxActualNativeDolbeaultCycles E M p (q+1)) :
    cxActualNativeDolbeaultClass E M p (q+1) u = 0 ↔
      ∃ h : cxActualNativeSmoothBidegree E M p q,
        cxActualNativeDolbeaultDifferential E M p q h = u.val :=
  cx_actual_native_dolbeault_class_zero_iff E M u

theorem cx_actual_native_dolbeault_zero_degree_class_eq_iff
    (u v : cxActualNativeDolbeaultCycles E M p 0) :
    cxActualNativeDolbeaultClass E M p 0 u = cxActualNativeDolbeaultClass E M p 0 v ↔
      u.val = v.val :=
  (cx_actual_native_dolbeault_class_eq_iff E M u v).trans ((Submodule.mem_bot ℂ).trans sub_eq_zero)

theorem cx_actual_native_dolbeault_zero_degree_class_zero_iff
    (u : cxActualNativeDolbeaultCycles E M p 0) :
    cxActualNativeDolbeaultClass E M p 0 u = 0 ↔ u.val = 0 :=
  (cx_actual_native_dolbeault_class_zero_iff E M u).trans (Submodule.mem_bot ℂ)

end

#print axioms cxActualNativeDolbeaultCohomology
#print axioms cxActualNativeDolbeaultClass
#print axioms cx_actual_native_dolbeault_class_surjective
#print axioms cx_actual_native_dolbeault_class_eq_iff
#print axioms cx_actual_native_dolbeault_class_zero_iff
#print axioms cx_actual_native_dolbeault_succ_class_eq_iff
#print axioms cx_actual_native_dolbeault_succ_class_zero_iff
#print axioms cx_actual_native_dolbeault_zero_degree_class_eq_iff
#print axioms cx_actual_native_dolbeault_zero_degree_class_zero_iff

end CannasHarness.Chapter14ActualComplexification
