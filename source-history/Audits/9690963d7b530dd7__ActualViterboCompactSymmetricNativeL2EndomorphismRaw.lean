import CannasHarness.Chapter11ViterboActualLpCompactSymmetric

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace CannasHarness.Smooth
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem ActualViterboCompactSymmetricNativeL2EndomorphismRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    ∃ K : Lp E (2:ℝ≥0∞) μ →L[ℝ] Lp E (2:ℝ≥0∞) μ,
      IsCompactOperator K ∧
        (∀ f,(K f : ℝ→E) =ᵐ[μ] actualViterboPeriodicInverse J k T (f : ℝ→E)) ∧
        ∀ f g,(∫ t,⟪K f t,g t⟫ ∂μ)=(∫ t,⟪f t,K g t⟫ ∂μ) :=
  ⟨actualViterboLpEndomorphism J k T hT,actual_viterbo_Lp_endomorphism_compact J k T hT,
    actual_viterbo_Lp_endomorphism_formula_ae J k T hT,
    actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJiso k T hT hn⟩

#print axioms ActualViterboCompactSymmetricNativeL2EndomorphismRaw
end CannasHarness.Smooth

