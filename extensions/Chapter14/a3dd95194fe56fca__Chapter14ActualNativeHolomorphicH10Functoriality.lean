import CannasHarness.Chapter14ActualNativeHolomorphicH10Pullback

/-!
# Actual identity and contravariant composition on H^(1,0)

The formulas are first true on the original cycles because their
fields use literal real mfderiv pullback. Their representatives give
the identities on the original cycle space modulo the actual zero incoming boundary.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Functoriality
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_h10_cycle_pullback_id (u : cxActualNativeDolbeaultCycles E M 1 0) :
    cxActualNativeDolbeaultH10CyclePullback E M E M id contMDiff_id u = u :=
  Subtype.ext (Subtype.ext (cx_native_field_pull_id E M u.val.val))

theorem cx_actual_native_h10_pullback_id :
    cxActualNativeDolbeaultH10Pullback E M E M id contMDiff_id = LinearMap.id := by
  apply (cx_actual_native_h10_pullback_unique E M E M id contMDiff_id LinearMap.id ?_).symm
  intro u
  rw [LinearMap.id_apply, cx_actual_native_h10_cycle_pullback_id]

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable (G P : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G] [TopologicalSpace P] [ChartedSpace G P]
    [IsManifold 𝓘(ℂ,G) ∞ P]

theorem cx_actual_native_h10_cycle_pullback_comp (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (h : N → P) (hh : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ h)
    (u : cxActualNativeDolbeaultCycles G P 1 0) :
    cxActualNativeDolbeaultH10CyclePullback E M G P (h ∘ g) (hh.comp hg) u =
      cxActualNativeDolbeaultH10CyclePullback E M F N g hg
        (cxActualNativeDolbeaultH10CyclePullback F N G P h hh u) :=
  Subtype.ext (Subtype.ext (cx_native_field_pull_comp E M F N G P g h
    (cx_actual_holomorphic_map_real_mdifferentiable E M F N g hg)
    (cx_actual_holomorphic_map_real_mdifferentiable F N G P h hh) u.val.val))

theorem cx_actual_native_h10_pullback_comp (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (h : N → P) (hh : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ h) :
    cxActualNativeDolbeaultH10Pullback E M G P (h ∘ g) (hh.comp hg) =
      (cxActualNativeDolbeaultH10Pullback E M F N g hg).comp
        (cxActualNativeDolbeaultH10Pullback F N G P h hh) := by
  apply (cx_actual_native_h10_pullback_unique E M G P (h ∘ g) (hh.comp hg) _ ?_).symm
  intro u
  rw [LinearMap.comp_apply, cx_actual_native_h10_pullback_class F N G P h hh,
    cx_actual_native_h10_pullback_class E M F N g hg,
    cx_actual_native_h10_cycle_pullback_comp E M F N G P g hg h hh u]

end Functoriality

#print axioms cx_actual_native_h10_cycle_pullback_id
#print axioms cx_actual_native_h10_pullback_id
#print axioms cx_actual_native_h10_cycle_pullback_comp
#print axioms cx_actual_native_h10_pullback_comp

end CannasHarness.Chapter14ActualComplexification
