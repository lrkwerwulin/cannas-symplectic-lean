import CannasHarness.Chapter11ViterboActualPeriodicL2Modulus

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function MeasureTheory
open scoped ContDiff
namespace CannasHarness.Smooth
open Ch11ViterboActualPeriodicL2Modulus Ch11ViterboActualPeriodicL1Bounds
open Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The actual inverse value and time-difference bound with a uniform forcing energy cap. -/
theorem ActualViterboBoundedEnergyUniformControlRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f)
    (B : ℝ) (hB : (∫ u in (0:ℝ)..T, ‖f u‖^2)≤B)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    (‖actualViterboPeriodicInverse J k T f t‖≤
      actualViterboL1BoundConst J k T * Real.sqrt (T*B)) ∧
    ‖actualViterboPeriodicInverse J k T f t-actualViterboPeriodicInverse J k T f s‖≤
      ‖J‖*Real.sqrt ((t-s)*B)+(t-s)*(|k| * ‖J‖*
        actualViterboL1BoundConst J k T)*Real.sqrt (T*B) := by
  have hu : 0≤T := hs.trans (hst.trans ht)
  have hnorm := actual_viterbo_L1_const_nonneg J k T
  have hsqr : Real.sqrt (T*actualViterboEnergy T f)≤Real.sqrt (T*B) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hu)
  constructor
  · exact (actual_viterbo_inverse_uniform_energy_bound J k T f hf (hs.trans hst) ht).trans
      (mul_le_mul_of_nonneg_left hsqr hnorm)
  · refine (actual_viterbo_inverse_L2_modulus J hJ k T f hf hs hst ht).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hst))) (norm_nonneg _)) ?_
    exact mul_le_mul_of_nonneg_left hsqr
      (mul_nonneg (sub_nonneg.mpr hst) (mul_nonneg
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hnorm))

#print axioms ActualViterboBoundedEnergyUniformControlRaw
end CannasHarness.Smooth

