import CannasHarness.Chapter11ViterboActualPeriodicLpCompact

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal
namespace CannasHarness.Smooth
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualPeriodicLpLinear
open Ch11ViterboActualPeriodicLpBounded Ch11ViterboActualPeriodicLpCompact
open Ch11ViterboActualSmoothPeriodicInverse
local instance (T : ℝ) : CompactSpace ↥(Icc (0:ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ActualViterboFullNativeL2CompactOperatorRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hNR : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) :
    ∃ K : Lp E (2:ℝ≥0∞) (volume.restrict (Ioc (0:ℝ) T)) →L[ℝ] C(↥(Icc (0:ℝ) T),E),
      IsCompactOperator K ∧
        (∀ f t,K f t=actualViterboPeriodicInverse J k T (f:ℝ→E) t) ∧
        ∀ f,K f ⟨T,right_mem_Icc.mpr hT⟩=K f ⟨0,left_mem_Icc.mpr hT⟩ := by
  refine ⟨actualViterboLpBoundedContinuousInverse J k T hT,
    actual_viterbo_full_Lp_compact_operator J k T hT,fun f t=>rfl,?_⟩
  exact fun f=>actual_viterbo_Lp_linear_cyclic_endpoints J hJ k T hT hNR f

#print axioms ActualViterboFullNativeL2CompactOperatorRaw
end CannasHarness.Smooth

