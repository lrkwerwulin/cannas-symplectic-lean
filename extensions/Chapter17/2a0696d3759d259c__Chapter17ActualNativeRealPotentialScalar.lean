import CannasHarness.Chapter17ActualHolomorphicNativeDerivative
import CannasHarness.Chapter14ActualNativeSmoothZeroPullback
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A truly smooth real function on the existing manifold enters the
literal native complex zero-form as its real-valued scalar. The
pullback along the same analytic map is ordinary precomposition. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Chapter14ActualComplexification Ch17ActualAnalyticPullback

abbrev cxNativeRealPotential (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {f : M → ℝ // ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f}

section RealScalar
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_native_real_potential_scalar_smooth (ρ : cxNativeRealPotential E M) :
    cxActualNativeScalarChartSmooth E M (fun x => (ρ.val x : ℂ)) := by
  letI : IsManifold 𝓘(ℝ,E) ∞ M := cx_same_complex_atlas_real E M ∞
  intro a
  have hA := contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (n := ∞) (x := a)
  have hR := (ρ.property.comp_contMDiffOn hA).contDiffOn
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hR

variable [FiniteDimensional ℝ E]

def cxNativeRealPotentialAsZero (ρ : cxNativeRealPotential E M) :
    cxActualNativeSmoothBidegree E M 0 0 :=
  cxActualNativeSmoothScalarZeroEquiv E M
    ⟨fun x => (ρ.val x : ℂ), cx_native_real_potential_scalar_smooth E M ρ⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_native_real_potential_chart_value (ρ : cxNativeRealPotential E M)
    (a : M) (z : E) :
    cxActualNativeScalarInChart E M a (fun x => (ρ.val x : ℂ)) z =
      (ρ.val ((chartAt E a).symm z) : ℂ) := rfl

theorem cx_native_real_potential_zero_value (ρ : cxNativeRealPotential E M) (x : M) :
    cxActualNativeZeroValue E M (cxNativeRealPotentialAsZero E M ρ).val x =
      (ρ.val x : ℂ) := rfl

end RealScalar

section AnalyticPullback
variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [CompleteSpace F]

def cxNativeRealPotentialPullback (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ω g)
    (ρ : cxNativeRealPotential F N) : cxNativeRealPotential E M :=
  ⟨ρ.val ∘ g, ρ.property.comp (analyticMap_native_real_smooth hg)⟩

variable [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem cx_native_real_potential_pullback_zero (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ω g) (ρ : cxNativeRealPotential F N) :
    cxNativeRealPotentialAsZero E M (cxNativeRealPotentialPullback E M F N g hg ρ) =
      cxActualNativePullbackZero E M F N g (hg.of_le le_top) (cxNativeRealPotentialAsZero F N ρ) :=
  Subtype.ext (cx_actual_native_zero_values_injective E M rfl)

end AnalyticPullback

#print axioms cx_native_real_potential_scalar_smooth
#print axioms cxNativeRealPotentialAsZero
#print axioms cx_native_real_potential_chart_value
#print axioms cx_native_real_potential_zero_value
#print axioms cxNativeRealPotentialPullback
#print axioms cx_native_real_potential_pullback_zero

end CannasHarness.Chapter17ActualKahlerGlobal
