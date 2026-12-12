import CannasHarness.Chapter11ViterboActualPeriodicSymmetry

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth
open Ch11ViterboActualPeriodicSymmetry Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ActualViterboNonresonantSmoothInverseIntegralSymmetryRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hisom : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f g : ℝ→E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfT : Periodic f T) (hgT : Periodic g T) :
    (∫ t in (0:ℝ)..T,⟪actualViterboPeriodicInverse J k T f t,g t⟫) =
      (∫ t in (0:ℝ)..T,⟪f t,actualViterboPeriodicInverse J k T g t⟫) := by
  refine actual_viterbo_smooth_inverse_symmetric J hJ hisom k T (Or.inl ?_) f g hf hg hfT hgT
  intro hc
  obtain ⟨n,h⟩ := (Real.cos_eq_one_iff _).mp hc
  exact hn n h

#print axioms ActualViterboNonresonantSmoothInverseIntegralSymmetryRaw
end CannasHarness.Smooth

