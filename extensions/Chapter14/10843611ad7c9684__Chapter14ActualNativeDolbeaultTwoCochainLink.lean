import CannasHarness.Chapter14ActualNativeDolbeaultOneCochainPullback
import CannasHarness.Chapter14ActualNativeHolomorphicTwoExterior

/-! The two adjacent maps of the actual native (0,2) Dolbeault
complex commute with the same true pullbacks. In particular the
mixed composite, taking the incoming operator on N and the outgoing
operator on M, is genuinely zero. No replacement complex is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1240000
noncomputable section

open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Links
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_h02_outgoing_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 2) :
    cxActualNativeDolbeaultDifferential E M 0 2 (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3) w) =
      cxActualNativePullbackThreeType E M F N g hg (0 : Fin 4)
        (cxActualNativeDolbeaultDifferential F N 0 2 w) :=
  (cx_actual_native_d_two_typed_pullback_three_bundled E M F N g hg (0 : Fin 3) w).2

theorem cx_actual_native_h02_cochain_squares (g : M → N) (hg : ContMDiff IC JC ∞ g) :
    (cxActualNativeDolbeaultDifferential E M 0 1).comp
        (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)) =
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)).comp
        (cxActualNativeDolbeaultDifferential F N 0 1) ∧
    (cxActualNativeDolbeaultDifferential E M 0 2).comp
        (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)) =
      (cxActualNativePullbackThreeType E M F N g hg (0 : Fin 4)).comp
        (cxActualNativeDolbeaultDifferential F N 0 2) := by
  constructor
  · apply LinearMap.ext
    exact cx_actual_native_h01_outgoing_pullback E M F N g hg
  · apply LinearMap.ext
    exact cx_actual_native_h02_outgoing_pullback E M F N g hg

theorem cx_actual_native_h02_cross_complex_composite_zero (g : M → N)
    (hg : ContMDiff IC JC ∞ g) :
    (cxActualNativeDolbeaultDifferential E M 0 2).comp
        ((cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)).comp
          (cxActualNativeDolbeaultDifferential F N 0 1)) = 0 := by
  apply LinearMap.ext
  intro u
  change cxActualNativeDolbeaultDifferential E M 0 2
    (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)
      (cxActualNativeDolbeaultDifferential F N 0 1 u)) = 0
  rw [cx_actual_native_h02_outgoing_pullback E M F N g hg]
  have hz : cxActualNativeDolbeaultDifferential F N 0 2
      (cxActualNativeDolbeaultDifferential F N 0 1 u) = 0 :=
    DFunLike.congr_fun (cx_actual_native_dolbeault_differential_square_zero F N 0 1) u
  rw [hz]
  exact map_zero (cxActualNativePullbackThreeType E M F N g hg (0 : Fin 4))

theorem cx_actual_native_h02_cross_composite_source_version_zero (g : M → N)
    (hg : ContMDiff IC JC ∞ g) :
    ((cxActualNativeDolbeaultDifferential E M 0 2).comp
        (cxActualNativeDolbeaultDifferential E M 0 1)).comp
      (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)) = 0 := by
  rw [LinearMap.comp_assoc, (cx_actual_native_h02_cochain_squares E M F N g hg).1]
  exact cx_actual_native_h02_cross_complex_composite_zero E M F N g hg

end Links

#print axioms cx_actual_native_h02_outgoing_pullback
#print axioms cx_actual_native_h02_cochain_squares
#print axioms cx_actual_native_h02_cross_complex_composite_zero
#print axioms cx_actual_native_h02_cross_composite_source_version_zero

end CannasHarness.Chapter14ActualComplexification
