import CannasHarness.Chapter14ActualNativeHolomorphicTwoProjections

/-!
# Actual incoming and outgoing bar-partial around bidegree (0,1)

The exact smooth typed field maps commute with both adjacent BG
differentials. They thus give true cycle and boundary preservation on
this original carrier before taking any quotient.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1180000
noncomputable section

open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Cochain
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_h01_incoming_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 0 0) :
    cxActualNativeDolbeaultDifferential E M 0 0 (cxActualNativePullbackZero E M F N g hg u) =
      cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)
        (cxActualNativeDolbeaultDifferential F N 0 0 u) :=
  Subtype.ext (cx_actual_native_bar_pullback_zero E M F N g hg u)

theorem cx_actual_native_h01_outgoing_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 1) :
    cxActualNativeDolbeaultDifferential E M 0 1 (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) w) =
      cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)
        (cxActualNativeDolbeaultDifferential F N 0 1 w) :=
  (cx_actual_native_d_one_typed_pullback_two_bundled E M F N g hg (0 : Fin 2) w).2

theorem cx_actual_native_h01_pullback_boundary (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeSmoothBidegree F N 0 1) (hu : u ∈ cxActualNativeDolbeaultBoundaries F N 0 1) :
    cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u ∈
      cxActualNativeDolbeaultBoundaries E M 0 1 := by
  change ∃ v : cxActualNativeSmoothBidegree F N 0 0,
    cxActualNativeDolbeaultDifferential F N 0 0 v = u at hu
  rcases hu with ⟨v,hv⟩
  change ∃ v : cxActualNativeSmoothBidegree E M 0 0,
    cxActualNativeDolbeaultDifferential E M 0 0 v = _
  exact ⟨cxActualNativePullbackZero E M F N g hg v,
    (cx_actual_native_h01_incoming_pullback E M F N g hg v).trans
      (congrArg (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)) hv)⟩

theorem cx_actual_native_h01_pullback_cycle (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeDolbeaultCycles F N 0 1) :
    cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u.val ∈
      cxActualNativeDolbeaultCycles E M 0 1 := by
  have hu : cxActualNativeDolbeaultDifferential F N 0 1 u.val = 0 := u.property
  change cxActualNativeDolbeaultDifferential E M 0 1
    (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u.val) = 0
  rw [cx_actual_native_h01_outgoing_pullback E M F N g hg u.val, hu]
  exact map_zero (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3))

def cxActualNativeDolbeaultOneCyclePullback (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    cxActualNativeDolbeaultCycles F N 0 1 →ₗ[ℂ] cxActualNativeDolbeaultCycles E M 0 1 where
  toFun u := ⟨cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) u.val,
    cx_actual_native_h01_pullback_cycle E M F N g hg u⟩
  map_add' u v := Subtype.ext
    ((cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)).map_add u.val v.val)
  map_smul' c u := Subtype.ext
    ((cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)).map_smul c u.val)

theorem cx_actual_native_h01_pullback_denominator (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (u : cxActualNativeDolbeaultCycles F N 0 1)
    (hu : u ∈ cxActualNativeDolbeaultBoundariesInCycles F N 0 1) :
    cxActualNativeDolbeaultOneCyclePullback E M F N g hg u ∈
      cxActualNativeDolbeaultBoundariesInCycles E M 0 1 :=
  cx_actual_native_h01_pullback_boundary E M F N g hg u.val hu

end Cochain

#print axioms cx_actual_native_h01_incoming_pullback
#print axioms cx_actual_native_h01_outgoing_pullback
#print axioms cx_actual_native_h01_pullback_boundary
#print axioms cx_actual_native_h01_pullback_cycle
#print axioms cxActualNativeDolbeaultOneCyclePullback
#print axioms cx_actual_native_h01_pullback_denominator

end CannasHarness.Chapter14ActualComplexification
