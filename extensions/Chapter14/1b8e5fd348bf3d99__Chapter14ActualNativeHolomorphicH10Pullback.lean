import CannasHarness.Chapter14ActualExactBoundaryQuotientMap
import CannasHarness.Chapter14ActualNativeHolomorphicTwoProjections

/-!
# Genuine H^(1,0) pullback on the original actual quotient

The native pullback of (1,0) one-forms commutes with the actual
(1,0) to (1,1) outgoing bar-partial. The incoming denominator is
literally zero at q = 0; the quotient nevertheless remains the true
existing BG quotient and uses its original class map.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Pullback
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

def cxActualNativeH10CycleClassEquiv :
    cxActualNativeDolbeaultCycles E M 1 0 ≃ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 1 0 :=
  LinearEquiv.ofBijective (cxActualNativeDolbeaultClass E M 1 0)
    ⟨fun u v h => Subtype.ext ((cx_actual_native_dolbeault_zero_degree_class_eq_iff E M u v).mp h),
      cx_actual_native_dolbeault_class_surjective E M 1 0⟩

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "ZE" => cxActualNativeDolbeaultCycles E M 1 0
local notation "BDE" => cxActualNativeDolbeaultBoundaries E M 1 0
local notation "ZF" => cxActualNativeDolbeaultCycles F N 1 0
local notation "BDF" => cxActualNativeDolbeaultBoundaries F N 1 0

theorem cx_actual_native_h10_outgoing_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 1 0) :
    cxActualNativeDolbeaultDifferential E M 1 0 (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) w) =
      cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3)
        (cxActualNativeDolbeaultDifferential F N 1 0 w) :=
  (cx_actual_native_d_one_typed_pullback_two_bundled E M F N g hg (1 : Fin 2) w).2

theorem cx_actual_native_h10_pullback_cycle (g : M → N) (hg : ContMDiff IC JC ∞ g) (u : ZF) :
    cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u.val ∈ ZE := by
  have hu : cxActualNativeDolbeaultDifferential F N 1 0 u.val = 0 := u.property
  change cxActualNativeDolbeaultDifferential E M 1 0
    (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u.val) = 0
  rw [cx_actual_native_h10_outgoing_pullback E M F N g hg u.val, hu]
  exact map_zero (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3))

def cxActualNativeDolbeaultH10CyclePullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    ZF →ₗ[ℂ] ZE where
  toFun u := ⟨cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u.val,
    cx_actual_native_h10_pullback_cycle E M F N g hg u⟩
  map_add' u v := Subtype.ext
    ((cxActualNativePullbackOneType E M F N g hg (1 : Fin 2)).map_add u.val v.val)
  map_smul' c u := Subtype.ext
    ((cxActualNativePullbackOneType E M F N g hg (1 : Fin 2)).map_smul c u.val)

theorem cx_actual_native_h10_zero_denominator_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : ZF) (hu : u.val ∈ BDF) :
    (cxActualNativeDolbeaultH10CyclePullback E M F N g hg u).val ∈ BDE := by
  have hv : u.val = 0 := (Submodule.mem_bot ℂ).mp hu
  apply (Submodule.mem_bot ℂ).mpr
  change cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u.val = 0
  rw [hv]
  exact map_zero (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2))

def cxActualNativeDolbeaultH10Pullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCohomology F N 1 0 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 1 0 :=
  cxActualExactBoundaryMap ZF BDF ZE BDE (cxActualNativeDolbeaultH10CyclePullback E M F N g hg)
    (cx_actual_native_h10_zero_denominator_pullback E M F N g hg)

theorem cx_actual_native_h10_pullback_class (g : M → N) (hg : ContMDiff IC JC ∞ g) (u : ZF) :
    cxActualNativeDolbeaultH10Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 1 0 u) =
      cxActualNativeDolbeaultClass E M 1 0 (cxActualNativeDolbeaultH10CyclePullback E M F N g hg u) :=
  cx_actual_exact_boundary_map_class ZF BDF ZE BDE
    (cxActualNativeDolbeaultH10CyclePullback E M F N g hg)
    (cx_actual_native_h10_zero_denominator_pullback E M F N g hg) u

theorem cx_actual_native_h10_pullback_unique (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (L : cxActualNativeDolbeaultCohomology F N 1 0 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 1 0)
    (hL : ∀ u : ZF, L (cxActualNativeDolbeaultClass F N 1 0 u) =
      cxActualNativeDolbeaultClass E M 1 0 (cxActualNativeDolbeaultH10CyclePullback E M F N g hg u)) :
    L = cxActualNativeDolbeaultH10Pullback E M F N g hg :=
  cx_actual_exact_boundary_maps_eq_of_classes ZF BDF ZE BDE L _
    (fun u => (hL u).trans (cx_actual_native_h10_pullback_class E M F N g hg u).symm)

end Pullback

#print axioms cxActualNativeH10CycleClassEquiv
#print axioms cx_actual_native_h10_outgoing_pullback
#print axioms cx_actual_native_h10_pullback_cycle
#print axioms cxActualNativeDolbeaultH10CyclePullback
#print axioms cx_actual_native_h10_zero_denominator_pullback
#print axioms cxActualNativeDolbeaultH10Pullback
#print axioms cx_actual_native_h10_pullback_class
#print axioms cx_actual_native_h10_pullback_unique

end CannasHarness.Chapter14ActualComplexification
