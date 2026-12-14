import CannasHarness.Chapter16ActualNativeHolomorphicExteriorNaturality
import CannasHarness.Chapter14ActualNativeTypedExteriorLinear

/-! Cannas HW12(3) hint for the literal native complexified tangent
forms: the already verified full exterior and actual type projectors
intertwine genuine holomorphic pullback in every finite degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1470000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {k : ℕ}

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_projected_exterior_finite_holomorphic_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) (r : Fin (k+2))
    (w : cxNativeCoeffTypeSections F N ∞ k p) :
    cxActualNativeTypedExteriorProjection E M r (cxActualNativePullbackSmoothType E M F N g hg p w) =
      cxActualNativePullbackSmoothType E M F N g hg r
        (cxActualNativeTypedExteriorProjection F N r w) := by
  let v : cxNativeCoeffSections F N ∞ k := ⟨w.val,w.property.1⟩
  change cxNativeCoeffTypeProjection E M r
      (cxActualNativeSmoothExterior E M (cxActualNativePullbackSmooth E M F N g hg v)) =
    cxActualNativePullbackSmoothType E M F N g hg r
      (cxNativeCoeffTypeProjection F N r (cxActualNativeSmoothExterior F N v))
  rw [cx_actual_native_d_finite_holomorphic_pullback_bundled E M F N g hg v]
  exact cx_actual_native_finite_typed_projection_pullback E M F N g hg r
    (cxActualNativeSmoothExterior F N v)

theorem cx_actual_native_partial_finite_holomorphic_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) (w : cxNativeCoeffTypeSections F N ∞ k p) :
    cxActualNativePartial E M (cxActualNativePullbackSmoothType E M F N g hg p w) =
      cxActualNativePullbackSmoothType E M F N g hg p.succ (cxActualNativePartial F N w) :=
  cx_actual_native_projected_exterior_finite_holomorphic_pullback E M F N g hg p p.succ w

theorem cx_actual_native_bar_partial_finite_holomorphic_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) (w : cxNativeCoeffTypeSections F N ∞ k p) :
    cxActualNativeBarPartial E M (cxActualNativePullbackSmoothType E M F N g hg p w) =
      cxActualNativePullbackSmoothType E M F N g hg p.castSucc (cxActualNativeBarPartial F N w) :=
  cx_actual_native_projected_exterior_finite_holomorphic_pullback E M F N g hg p p.castSucc w

theorem cx_actual_native_partial_finite_holomorphic_pullback_linear (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) :
    (cxActualNativePartialLinear E M p).comp (cxActualNativePullbackSmoothType E M F N g hg p) =
      (cxActualNativePullbackSmoothType E M F N g hg p.succ).comp (cxActualNativePartialLinear F N p) := by
  apply LinearMap.ext
  intro w
  exact cx_actual_native_partial_finite_holomorphic_pullback E M F N g hg p w

theorem cx_actual_native_bar_partial_finite_holomorphic_pullback_linear (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) :
    (cxActualNativeBarPartialLinear E M p).comp (cxActualNativePullbackSmoothType E M F N g hg p) =
      (cxActualNativePullbackSmoothType E M F N g hg p.castSucc).comp (cxActualNativeBarPartialLinear F N p) := by
  apply LinearMap.ext
  intro w
  exact cx_actual_native_bar_partial_finite_holomorphic_pullback E M F N g hg p w

end

#print axioms cx_actual_native_projected_exterior_finite_holomorphic_pullback
#print axioms cx_actual_native_partial_finite_holomorphic_pullback
#print axioms cx_actual_native_bar_partial_finite_holomorphic_pullback
#print axioms cx_actual_native_partial_finite_holomorphic_pullback_linear
#print axioms cx_actual_native_bar_partial_finite_holomorphic_pullback_linear

end CannasHarness.Chapter14ActualComplexification
