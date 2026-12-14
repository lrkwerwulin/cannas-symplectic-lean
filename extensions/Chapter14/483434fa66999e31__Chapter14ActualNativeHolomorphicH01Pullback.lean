import CannasHarness.Chapter14ActualExactBoundaryQuotientMap
import CannasHarness.Chapter14ActualNativeDolbeaultOneCochainPullback

/-!
# Holomorphic pullback on the actual native H^(0,1) quotient

The denominator is exactly the range of the accepted incoming
bar-partial inside the kernel of the accepted outgoing one. No
extra notion of exactness, representative choice or comparison is
inserted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section ClassMap
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "ZE" => cxActualNativeDolbeaultCycles E M 0 1
local notation "BE" => cxActualNativeDolbeaultBoundaries E M 0 1
local notation "ZF" => cxActualNativeDolbeaultCycles F N 0 1
local notation "BF" => cxActualNativeDolbeaultBoundaries F N 0 1

def cxActualNativeDolbeaultH01Pullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCohomology F N 0 1 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 1 :=
  cxActualExactBoundaryMap ZF BF ZE BE (cxActualNativeDolbeaultOneCyclePullback E M F N g hg)
    (cx_actual_native_h01_pullback_denominator E M F N g hg)

theorem cx_actual_native_h01_pullback_class (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : ZF) :
    cxActualNativeDolbeaultH01Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 1 u) =
      cxActualNativeDolbeaultClass E M 0 1 (cxActualNativeDolbeaultOneCyclePullback E M F N g hg u) :=
  cx_actual_exact_boundary_map_class ZF BF ZE BE
    (cxActualNativeDolbeaultOneCyclePullback E M F N g hg)
    (cx_actual_native_h01_pullback_denominator E M F N g hg) u

theorem cx_actual_native_h01_pullback_unique (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (L : cxActualNativeDolbeaultCohomology F N 0 1 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 1)
    (hL : ∀ u : ZF, L (cxActualNativeDolbeaultClass F N 0 1 u) =
      cxActualNativeDolbeaultClass E M 0 1 (cxActualNativeDolbeaultOneCyclePullback E M F N g hg u)) :
    L = cxActualNativeDolbeaultH01Pullback E M F N g hg :=
  cx_actual_exact_boundary_maps_eq_of_classes ZF BF ZE BE L _
    (fun u => (hL u).trans (cx_actual_native_h01_pullback_class E M F N g hg u).symm)

end ClassMap

#print axioms cxActualNativeDolbeaultH01Pullback
#print axioms cx_actual_native_h01_pullback_class
#print axioms cx_actual_native_h01_pullback_unique

end CannasHarness.Chapter14ActualComplexification
