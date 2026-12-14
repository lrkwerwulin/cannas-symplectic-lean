import CannasHarness.Chapter14ActualNativeDolbeaultTwoCochainCharts
import CannasHarness.Chapter14ActualExactBoundaryQuotientMap

/-! The literal ker/im quotient in bidegree (0,2). Both adjacent
genuine cochain maps are used, so cycles and actual exact
representatives are preserved, not merely an equivalence relation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1460000
noncomputable section

open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Quotient
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "ZE" => cxActualNativeDolbeaultCycles E M 0 2
local notation "BE" => cxActualNativeDolbeaultBoundaries E M 0 2
local notation "ZF" => cxActualNativeDolbeaultCycles F N 0 2
local notation "BF" => cxActualNativeDolbeaultBoundaries F N 0 2

theorem cx_actual_native_h02_pullback_cycle (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : ZF) :
    cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) u.val ∈ ZE := by
  have hu : cxActualNativeDolbeaultDifferential F N 0 2 u.val = 0 := u.property
  change cxActualNativeDolbeaultDifferential E M 0 2
    (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) u.val) = 0
  rw [cx_actual_native_h02_outgoing_pullback E M F N g hg u.val, hu]
  exact map_zero (cxActualNativePullbackThreeType E M F N g hg (0 : Fin 4))

def cxActualNativeDolbeaultTwoCyclePullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    ZF →ₗ[ℂ] ZE where
  toFun u := ⟨cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) u.val,
    cx_actual_native_h02_pullback_cycle E M F N g hg u⟩
  map_add' u v := Subtype.ext
    ((cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)).map_add u.val v.val)
  map_smul' c u := Subtype.ext
    ((cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)).map_smul c u.val)

theorem cx_actual_native_h02_pullback_boundary (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 0 2) (hu : u ∈ BF) :
    cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) u ∈ BE := by
  change ∃ v : cxActualNativeSmoothBidegree F N 0 1,
    cxActualNativeDolbeaultDifferential F N 0 1 v = u at hu
  obtain ⟨v,hv⟩ := hu
  change ∃ v : cxActualNativeSmoothBidegree E M 0 1,
    cxActualNativeDolbeaultDifferential E M 0 1 v = _
  exact ⟨cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) v,
    (cx_actual_native_h01_outgoing_pullback E M F N g hg v).trans
      (congrArg (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)) hv)⟩

theorem cx_actual_native_h02_pullback_denominator (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : ZF) (hu : u ∈ cxActualNativeDolbeaultBoundariesInCycles F N 0 2) :
    cxActualNativeDolbeaultTwoCyclePullback E M F N g hg u ∈
      cxActualNativeDolbeaultBoundariesInCycles E M 0 2 :=
  cx_actual_native_h02_pullback_boundary E M F N g hg u.val hu

theorem cx_actual_native_h02_actual_difference_primitive (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (u v : ZF) (η : cxActualNativeSmoothBidegree F N 0 1)
    (hη : cxActualNativeDolbeaultDifferential F N 0 1 η = u.val - v.val) :
    cxActualNativeDolbeaultDifferential E M 0 1
      (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) η) =
      (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg u).val -
        (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg v).val := by
  rw [cx_actual_native_h01_outgoing_pullback E M F N g hg, hη]
  exact map_sub (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)) u.val v.val

def cxActualNativeDolbeaultH02Pullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCohomology F N 0 2 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 2 :=
  cxActualExactBoundaryMap ZF BF ZE BE (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg)
    (cx_actual_native_h02_pullback_denominator E M F N g hg)

theorem cx_actual_native_h02_pullback_class (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : ZF) :
    cxActualNativeDolbeaultH02Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 2 u) =
      cxActualNativeDolbeaultClass E M 0 2 (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg u) :=
  cx_actual_exact_boundary_map_class ZF BF ZE BE
    (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg)
    (cx_actual_native_h02_pullback_denominator E M F N g hg) u

theorem cx_actual_native_h02_pullback_unique (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (L : cxActualNativeDolbeaultCohomology F N 0 2 →ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 2)
    (hL : ∀ u : ZF, L (cxActualNativeDolbeaultClass F N 0 2 u) =
      cxActualNativeDolbeaultClass E M 0 2 (cxActualNativeDolbeaultTwoCyclePullback E M F N g hg u)) :
    L = cxActualNativeDolbeaultH02Pullback E M F N g hg :=
  cx_actual_exact_boundary_maps_eq_of_classes ZF BF ZE BE L _
    (fun u => (hL u).trans (cx_actual_native_h02_pullback_class E M F N g hg u).symm)

end Quotient

#print axioms cx_actual_native_h02_pullback_cycle
#print axioms cxActualNativeDolbeaultTwoCyclePullback
#print axioms cx_actual_native_h02_pullback_boundary
#print axioms cx_actual_native_h02_pullback_denominator
#print axioms cx_actual_native_h02_actual_difference_primitive
#print axioms cxActualNativeDolbeaultH02Pullback
#print axioms cx_actual_native_h02_pullback_class
#print axioms cx_actual_native_h02_pullback_unique

end CannasHarness.Chapter14ActualComplexification
