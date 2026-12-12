import CannasHarness.Chapter19NativeHessianTaylorBound
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Ch19ShortAnalyticRaw
open Variation.Ch19ShortIntervalPoincare Variation.Ch19ActualQuadraticTaylor Variation.Ch19NativeHessianTaylorBound

theorem raw01_Cauchy_Schwarz (g : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * (∫ t in a..b, (g t) ^ 2) := sq_integral_le_length_integral_sq g a b hab hg

theorem raw02_endpoint_energy {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (u : ℝ → A) (a b t : ℝ) (hab : a < b) (hu : ContDiffOn ℝ ∞ u (Icc a b)) (ha : u a = 0) (ht : t ∈ Icc a b) :
    ‖u t‖ ^ 2 ≤ (b - a) * (∫ s in a..b, ‖derivWithin u (Icc a b) s‖ ^ 2) := endpoint_norm_sq_le_energy u a b t hab hu ha ht

theorem raw03_Poincare_no_Hilbert_assumption {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (u : ℝ → A) (a b : ℝ) (hab : a < b) (hu : ContDiffOn ℝ ∞ u (Icc a b)) (ha : u a = 0) :
    (∫ t in a..b, ‖u t‖ ^ 2) ≤ (b - a) ^ 2 * (∫ t in a..b, ‖derivWithin u (Icc a b) t‖ ^ 2) := coarse_poincare u a b hab hu ha

theorem raw04_actual_subinterval_FTC (u : ℝ → ℝ) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) : (∫ t in c..d, derivWithin u (Icc a b) t) = u d - u c :=
  actual_subinterval_FTC u a b c d hab hac hcd hdb hu

theorem raw05_zero_length_FTC (u : ℝ → ℝ) (a b c : ℝ) (hab : a < b) (hac : a ≤ c) (hcb : c ≤ b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) : (∫ t in c..c, derivWithin u (Icc a b) t) = u c - u c :=
  actual_subinterval_FTC u a b c c hab hac le_rfl hcb hu

theorem raw06_actual_scalar_Taylor (φ : ℝ → ℝ) (q : ℝ) (hφ : ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, 2 * q ≤ derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t) :
    φ 0 + derivWithin φ (Icc (0 : ℝ) 1) 0 + q ≤ φ 1 := actual_quadratic_lower_bound φ q hφ h2

theorem raw07_TRUE_native_Hessian_not_remainder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (F : V → ℝ) (z w : V) (q : ℝ) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hseg : MapsTo (fun t : ℝ => z + t • w) (Icc (0 : ℝ) 1) U)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, 2 * q ≤ (fderiv ℝ (fderiv ℝ F) (z + t • w) w) w) :
    F z + fderiv ℝ F z w + q ≤ F (z + w) := actual_hessian_taylor_lower_bound U F z w q hU hF hseg h2

theorem raw08_zero_dimensional_Poincare (u : ℝ → (Fin 0 → ℝ)) (a b : ℝ) (hab : a < b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) (ha : u a = 0) :
    (∫ t in a..b, ‖u t‖ ^ 2) ≤ (b - a) ^ 2 * (∫ t in a..b, ‖derivWithin u (Icc a b) t‖ ^ 2) := coarse_poincare u a b hab hu ha

#print axioms raw01_Cauchy_Schwarz
#print axioms raw02_endpoint_energy
#print axioms raw03_Poincare_no_Hilbert_assumption
#print axioms raw04_actual_subinterval_FTC
#print axioms raw05_zero_length_FTC
#print axioms raw06_actual_scalar_Taylor
#print axioms raw07_TRUE_native_Hessian_not_remainder
#print axioms raw08_zero_dimensional_Poincare
end CannasHarness.Ch19ShortAnalyticRaw
