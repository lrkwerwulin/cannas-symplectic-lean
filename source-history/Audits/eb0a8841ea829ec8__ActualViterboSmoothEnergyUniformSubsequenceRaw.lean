import CannasHarness.Chapter11ViterboActualPeriodicCompactness

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction
namespace CannasHarness.Smooth
open Ch11ViterboActualPeriodicCompactness Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem ActualViterboSmoothEnergyUniformSubsequenceRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T B : ℝ) (hT : 0≤T)
    (f : ℕ→ℝ→E) (hf : ∀n,ContDiff ℝ ∞ (f n)) (hP : ∀n,Periodic (f n) T)
    (hB : ∀n,(∫ t in (0:ℝ)..T,‖f n t‖^2)≤B) :
    ∃ y : (↥(Icc (0:ℝ) T)) →ᵇ E, ∃ ψ : ℕ→ℕ, StrictMono ψ ∧
      ∀ε>0,∀ᶠ n in atTop,∀t : (↥(Icc (0:ℝ) T)),
        dist (actualViterboPeriodicInverse J k T (f (ψ n)) t) (y t)<ε :=
  actual_viterbo_smooth_energy_uniform_subsequence J hJ k T B hT f hf hP hB

#print axioms ActualViterboSmoothEnergyUniformSubsequenceRaw
end CannasHarness.Smooth

