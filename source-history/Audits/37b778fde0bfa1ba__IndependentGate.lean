import CannasHarness.Chapter19NativeManifoldNecessaryVariation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Ch19FirstVariationRaw
open Variation Variation.Ch19 Variation.Ch19ActualEndpointVariation Variation.Ch19ActualFirstVariation
open Variation.Ch19ActualVariationByParts Variation.Ch19ActualEulerLagrange Variation.Ch19NativeManifoldNecessaryVariation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem raw01_literal_admissibility (U : Set A) (γ c : ℝ → A) (a b : ℝ) : endpointVariationAdmissibilityStatement U γ c a b :=
  endpointVariationAdmissibility U γ c a b

theorem raw02_literal_complete_first_variation (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ) : firstVariationStatement U F γ c a b :=
  firstVariation U F γ c a b

theorem raw03_literal_actual_stationarity (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : minimizingEndpointStationarityStatement U F γ a b :=
  minimizingEndpointStationarity U F γ a b

theorem raw04_literal_necessary_EL (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ) : minimizingEulerLagrangeStatement U F γ a b :=
  minimizingEulerLagrange U F γ a b

theorem raw05_true_native_variation_velocity (γ c : ℝ → A) (a b ε t : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ ∞ γ (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (ht : t ∈ Icc a b) :
    derivWithin (endpointVariation γ c ε) (Icc a b) t = derivWithin γ (Icc a b) t + ε • derivWithin c (Icc a b) t :=
  endpointVariation_derivWithin γ c a b ε t hab hg hc ht

theorem raw06_radius_not_supplied (U : Set A) (γ c : ℝ → A) (a b : ℝ) (hU : IsOpen U)
    (hg : IsAdmissible U γ a b (γ a) (γ b)) (hc : IsEndpointVariationField c a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r → IsAdmissible U (endpointVariation γ c ε) a b (γ a) (γ b) :=
  exists_actual_variation_radius U γ c a b hU hg hc

theorem raw07_derived_action_derivative (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A)))
    (hg : IsAdmissible U γ a b (γ a) (γ b)) (hc : IsEndpointVariationField c a b) :
    HasDerivAt (fun ε => action F (endpointVariation γ c ε) a b)
      (∫ t in a..b, fderiv ℝ (fun x : A => F (x, derivWithin γ (Icc a b) t)) (γ t) (c t) +
        fderiv ℝ (fun v : A => F (γ t, v)) (derivWithin γ (Icc a b) t) (derivWithin c (Icc a b) t)) 0 :=
  firstVariation_raw U F γ c a b hab hU hF hg hc

theorem raw08_minimizer_genuine_local_min (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ)
    (hU : IsOpen U) (hg : IsMinimizing U F γ a b) (hc : IsEndpointVariationField c a b) :
    IsLocalMin (fun ε : ℝ => action F (endpointVariation γ c ε) a b) 0 :=
  minimizing_actual_parameter_local_min U F γ c a b hU hg hc

theorem raw09_genuine_fundamental_lemma (Q : ℝ → A →L[ℝ] ℝ) (a b : ℝ) (hQ : ContinuousOn Q (Icc a b))
    (h : ∀ c : ℝ → A, IsEndpointVariationField c a b → ∫ t in a..b, Q t (c t) = 0) :
    ∀ t ∈ Ioo a b, Q t = 0 :=
  covector_zero_of_actual_endpoint_tests Q a b hQ h

theorem raw10_actual_integration_by_parts (Q : ℝ → A →L[ℝ] ℝ) (c : ℝ → A) (a b : ℝ)
    (hab : a < b) (hQ : ContDiffOn ℝ ∞ Q (Icc a b)) (hc : IsEndpointVariationField c a b) :
    (∫ t in a..b, Q t (derivWithin c (Icc a b) t)) = -(∫ t in a..b, derivWithin (fun s => Q s (c t)) (Icc a b) t) :=
  actual_covector_integration_by_parts Q c a b hab hQ hc

theorem raw11_no_assumed_EL_or_stationarity (U : Set A) (F : A × A → ℝ) (γ : ℝ → A) (a b : ℝ)
    (hab : a < b) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set A))) (hg : IsMinimizing U F γ a b) :
    EulerLagrangeOn F γ a b :=
  minimizingEulerLagrange U F γ a b hab hU hF hg

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

theorem raw12_true_chart_EL (L : TangentBundle I M → ℝ) (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (p : M) (γ : ℝ → M) (a b : ℝ) (hab : a < b) (hg : IsActionMinimizer L a b (γ a) (γ b) γ)
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) :
    EulerLagrangeOn (Ch19.chartLagrangian L p) ((chartAt E p) ∘ γ) a b :=
  native_chart_minimizer_EulerLagrange L hL p γ a b hab hg hU

theorem raw13_actual_MANIFOLD_action_derivative (L : TangentBundle I M → ℝ) (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (p : M) (γ : ℝ → M) (c : ℝ → E) (a b : ℝ) (hab : a < b) (hg : IsActionMinimizer L a b (γ a) (γ b) γ)
    (hU : MapsTo γ (Icc a b) (chartAt E p).source) (hc : IsEndpointVariationField c a b) :
    HasDerivAt (fun ε => manifoldAction L (nativeChartVariation p γ c ε) a b) 0 0 :=
  native_chart_minimizer_actual_stationarity L hL p γ c a b hab hg hU hc

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem raw14_actual_chart_interval_constructed (γ : ℝ → M) (a b t : ℝ)
    (hg : ContMDiffOn R I ∞ γ (Icc a b)) (ht : t ∈ Ioo a b) :
    ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧ MapsTo γ (Icc c d) (chartAt E (γ t)).source :=
  exists_actual_chart_interval γ a b t hg ht

theorem raw15_ARBITRARY_MANIFOLD_no_global_chart [FiniteDimensional ℝ E]
    (L : TangentBundle I M → ℝ) (hL : ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L)
    (γ : ℝ → M) (a b : ℝ) (p q : M) (hab : a < b) (hg : IsActionMinimizer L a b p q γ) :
    ∀ t ∈ Ioo a b, ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧
      MapsTo γ (Icc c d) (chartAt E (γ t)).source ∧
      EulerLagrangeOn (Ch19.chartLagrangian L (γ t)) ((chartAt E (γ t)) ∘ γ) c d ∧
      ∀ v : ℝ → E, IsEndpointVariationField v c d →
        HasDerivAt (fun ε => manifoldAction L (nativeChartVariation (γ t) γ v ε) c d) 0 0 :=
  manifold_minimizer_every_interior_time L hL γ a b p q hab hg

theorem raw16_zero_dimensional_EL (U : Set (Fin 0 → ℝ)) (F : (Fin 0 → ℝ) × (Fin 0 → ℝ) → ℝ) (γ : ℝ → (Fin 0 → ℝ)) (a b : ℝ) :
    minimizingEulerLagrangeStatement U F γ a b := minimizingEulerLagrange U F γ a b

#print axioms raw01_literal_admissibility
#print axioms raw02_literal_complete_first_variation
#print axioms raw03_literal_actual_stationarity
#print axioms raw04_literal_necessary_EL
#print axioms raw05_true_native_variation_velocity
#print axioms raw06_radius_not_supplied
#print axioms raw07_derived_action_derivative
#print axioms raw08_minimizer_genuine_local_min
#print axioms raw09_genuine_fundamental_lemma
#print axioms raw10_actual_integration_by_parts
#print axioms raw11_no_assumed_EL_or_stationarity
#print axioms raw12_true_chart_EL
#print axioms raw13_actual_MANIFOLD_action_derivative
#print axioms raw14_actual_chart_interval_constructed
#print axioms raw15_ARBITRARY_MANIFOLD_no_global_chart
#print axioms raw16_zero_dimensional_EL
end CannasHarness.Ch19FirstVariationRaw
