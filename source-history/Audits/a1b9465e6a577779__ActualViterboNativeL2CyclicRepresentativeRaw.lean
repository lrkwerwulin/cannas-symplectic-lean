import CannasHarness.Chapter11ViterboActualPeriodicLpLinear

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
namespace CannasHarness.Smooth
open Ch11ViterboActualPeriodicLpLinear Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ActualViterboNativeL2CyclicRepresentativeRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hNR : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) :
    ∃ K : Lp E (2:ℝ≥0∞) (volume.restrict (Ioc (0:ℝ) T)) →ₗ[ℝ] C(↥(Icc (0:ℝ) T),E),
      ∀ u,
        (K u ⟨T,right_mem_Icc.mpr hT⟩=K u ⟨0,left_mem_Icc.mpr hT⟩) ∧
          ∀ g : ℝ→E, (u : ℝ→E) =ᵐ[volume.restrict (Ioc (0:ℝ) T)] g →
            ∀ t : ↥(Icc (0:ℝ) T),K u t=actualViterboPeriodicInverse J k T g t := by
  refine ⟨actualViterboLpLinearIntoContinuous J k T hT,fun u=>⟨
    actual_viterbo_Lp_linear_cyclic_endpoints J hJ k T hT hNR u,?_⟩⟩
  intro g hg t
  change actualViterboPeriodicInverse J k T (u : ℝ→E) t=actualViterboPeriodicInverse J k T g t
  exact actual_viterbo_period_formula_ae_independent J k T hT hg t.2

#print axioms ActualViterboNativeL2CyclicRepresentativeRaw
end CannasHarness.Smooth

