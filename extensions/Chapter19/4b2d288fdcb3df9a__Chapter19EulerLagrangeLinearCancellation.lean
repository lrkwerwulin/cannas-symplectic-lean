import CannasHarness.Chapter19NativeHessianTaylorBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19EulerLagrangeLinearCancellation
open Ch19ActualFirstVariation Ch19ActualVariationByParts
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The converse direction ONLY to stationarity, not to minimization:
original pointwise E-L cancels the actual first parameter derivative. -/
theorem eulerLagrange_actual_stationarity (U : Set A) (F : A × A → ℝ) (γ u : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hu : IsEndpointVariationField u a b)
    (hEL : EulerLagrangeOn F γ a b) :
    HasDerivAt (fun ε => action F (endpointVariation γ u ε) a b) 0 0 := by
  have h := firstVariation U F γ u a b hab hU hF hγ hu
  have hzero : (∫ t in a..b,
      fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc a b) t)) (γ t) (u t) -
      derivWithin (fun s => fderiv ℝ (fun v : A => F (γ s, v)) (derivWithin γ (Icc a b) s) (u t)) (Icc a b) t) = 0 := by
    calc
      _ = ∫ _t in a..b, (0 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le hab.le (by
        intro t ht
        exact sub_eq_zero.mpr (hEL t ht (u t)))
      _ = 0 := by simp
  have hz := h.2.trans hzero
  have hd := h.1
  rwa [hz] at hd

/-- Cancellation of the ACTUAL full Frechet linear phase term from E-L.
No action minimum or linear-term-zero witness is an input. -/
theorem eulerLagrange_linear_phase_integral_zero (U : Set A) (F : A × A → ℝ) (γ u : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hγ : IsAdmissible U γ a b (γ a) (γ b)) (hu : IsEndpointVariationField u a b)
    (hEL : EulerLagrangeOn F γ a b) :
    (∫ t in a..b, fderiv ℝ F (phase γ a b t) (phase u a b t)) = 0 := by
  have hd := firstVariation_raw U F γ u a b hab hU hF hγ hu
  have hs := eulerLagrange_actual_stationarity U F γ u a b hab hU hF hγ hu hEL
  have hz := hd.unique hs
  have heq : (∫ t in a..b, fderiv ℝ F (phase γ a b t) (phase u a b t)) =
      ∫ t in a..b, fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc a b) t)) (γ t) (u t) +
        fderiv ℝ (fun v : A => F (γ t, v)) (derivWithin γ (Icc a b) t) (derivWithin u (Icc a b) t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    have hp : phase γ a b t ∈ U ×ˢ (univ : Set A) := ⟨hγ.2.1 ht, mem_univ _⟩
    have hfd := ((hF.differentiableOn (by simp)) _ hp).differentiableAt ((hU.prod isOpen_univ).mem_nhds hp)
    exact fderiv_split_partials F (γ t) (derivWithin γ (Icc a b) t) (u t) (derivWithin u (Icc a b) t) hfd
  exact heq.trans hz

#print axioms eulerLagrange_actual_stationarity
#print axioms eulerLagrange_linear_phase_integral_zero
end CannasHarness.Variation.Ch19EulerLagrangeLinearCancellation
