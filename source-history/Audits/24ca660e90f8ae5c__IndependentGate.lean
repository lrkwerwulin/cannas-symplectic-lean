import CannasHarness.Chapter30ActualLiteralLiouvilleRegularDensityInterface

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30DirectRegularSource
open CannasHarness.Smooth.Ch30ActualAffineSupport
open CannasHarness.Smooth.Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold
namespace RawCh30LiteralLiouville

section Source

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
local notation "ES" => RealCoordinates (2*n)

omit [MeasurableSpace M] in
theorem raw_original_coordinate_density_positive
    (w : SymplecticForm ES M) (p : M) (x : ES) (hx : x∈(chartAt ES p).target) :
    0 < Real.sqrt (Matrix.det (show Matrix (Fin (2*n)) (Fin (2*n)) ℝ from
      fun i j => Form.inChart w.form p x ![EuclideanSpace.single i 1,EuclideanSpace.single j 1])) :=
  actual_original_liouvilleDensity_pos w p x hx

theorem raw_nonempty_original_liouville_chart_null_full_support_nonzero [Nonempty M]
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) :
    (∀ p : M, ∀ A : Set ES, MeasurableSet A → A ⊆ (chartAt ES p).target →
      (volume:Measure ES) A=0 → η.measure ((chartAt ES p).symm '' A)=0) ∧
    (∀ U : Set M, IsOpen U → U.Nonempty → 0<η.measure U) ∧ η.measure≠0 := by
  refine ⟨actual_original_liouville_native_chart_haar_ac w η,?_,actual_original_liouville_nonzero w η⟩
  letI := actual_original_liouville_charges_nonempty_open w η
  intro U hU h0
  exact hU.measure_pos η.measure h0
end Source

section Zero
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (RealCoordinates 0) X]
  [IsManifold 𝓘(ℝ,RealCoordinates 0) ∞ X]

/-- Empty determinant calibration of the actual density definition. -/
theorem raw_original_dimension_zero_density_one
    (w : SymplecticForm (RealCoordinates (2*0)) X) (p : X) (x : RealCoordinates (2*0)) :
    liouvilleDensity w p x=1 := by
  letI : IsEmpty (Fin (2*0)) := ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
  rw [liouvilleDensity,Matrix.det_isEmpty,Real.sqrt_one]
end Zero

section Whole
variable {n : ℕ} {I : Type} [Fintype I] {M : Type*}
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)
local notation "TG" => (I→Circle)
local notation "Y" => (I→ℝ)
local instance rawChart : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

/-- Original measure with no extra nonzero, Haar AC or critical-null
inputs. Finiteness is literal finiteness of the common fixer set. -/
theorem raw_original_DH_ac_iff_true_fixer_set_finite
    (ψ : SmoothAction (CircleProductModel I) TG ES M) (w : SymplecticForm ES M)
    (η : LiouvilleMeasure w) (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    η.measure.map μ ≪ ν ↔ {g : TG | ∀ p : M, ψ.action g p=p}.Finite := by
  rw [←actual_global_smooth_action_kernel_carrier ψ,←Set.finite_coe_iff]
  exact actual_original_liouville_whole_DH_ac_iff_finite_kernel ψ w η μ hμ ν

omit [Nonempty M] [BorelSpace M] [MeasurableSpace TD] [BorelSpace TD] in
theorem raw_original_finite_fixer_critical_preimage_is_null
    (ψ : SmoothAction (CircleProductModel I) TG ES M) (w : SymplecticForm ES M)
    (η : LiouvilleMeasure w) (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (h : {g : TG | ∀ p : M, ψ.action g p=p}.Finite) :
    η.measure {p | ¬Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,TD) μ p : ES→L[ℝ]TD)}=0 := by
  rw [←actual_global_smooth_action_kernel_carrier ψ,←Set.finite_coe_iff] at h
  exact actual_original_liouville_finite_kernel_critical_source_null ψ w η μ hμ h

/-- Same polynomial with no coordinate renormalization and no
asserted existence outside the indicated original regular window. -/
theorem raw_polynomial_on_same_named_original_regular_source
    (ψ : SmoothAction (CircleProductModel I) TG ES M) (w : SymplecticForm ES M)
    (η : LiouvilleMeasure w) (μ : M→TD) (hμ : IsMomentMap ψ w μ) (e : TD ≃L[ℝ]Y)
    (U : Set Y) (hU : MeasurableSet U)
    (hUreg : ∀ p : M, e (μ p)∈U →
      Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,Y) (e ∘ μ) p : ES→L[ℝ]Y))
    (P : MvPolynomial I ℝ) (hDeg : P.totalDegree≤n-Fintype.card I)
    (hPos : ∀ x∈U, 0≤MvPolynomial.eval x P)
    (hP : (η.measure.map (e ∘ μ)).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P))) :
    ((η.measure.map (e ∘ μ)) ≪ (volume : Measure Y) ↔
      {g : TG | ∀ p : M, ψ.action g p=p}.Finite) ∧
    P.totalDegree≤n-Fintype.card I ∧ (∀ x∈U, 0≤MvPolynomial.eval x P) ∧
    (Measure.map (e ∘ μ) (η.measure.restrict
      {p | Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,Y) (e ∘ μ) p : ES→L[ℝ]Y)})).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P)) := by
  rw [←actual_global_smooth_action_kernel_carrier ψ,←Set.finite_coe_iff]
  exact actual_original_liouville_regular_window_and_whole_AC_interface
    ψ w η μ hμ e U hU (fun p hp => hUreg p hp) P hDeg hPos hP

omit [T2Space M] [Nonempty M] [PreconnectedSpace M] [BorelSpace M] [SecondCountableTopology M]
  [MeasurableSpace TD] [BorelSpace TD] in
theorem raw_whole_measurable_density_matches_original_window_polynomial
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (μ : M→TD) (e : TD ≃L[ℝ]Y)
    (U : Set Y) (hU : MeasurableSet U) (P : MvPolynomial I ℝ)
    (hPos : ∀ x∈U, 0≤MvPolynomial.eval x P)
    (hP : (η.measure.map (e ∘ μ)).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P)))
    (r : Y→ℝ≥0∞) (hr : Measurable r) (hR : η.measure.map (e ∘ μ)=(volume : Measure Y).withDensity r) :
    (fun x => (r x).toReal) =ᵐ[(volume : Measure Y).restrict U] fun x => MvPolynomial.eval x P :=
  (actual_original_liouville_window_density_agrees_ae w η (e ∘ μ) U hU P hPos hP r hr hR).2
end Whole

#print axioms raw_original_coordinate_density_positive
#print axioms raw_nonempty_original_liouville_chart_null_full_support_nonzero
#print axioms raw_original_dimension_zero_density_one
#print axioms raw_original_DH_ac_iff_true_fixer_set_finite
#print axioms raw_original_finite_fixer_critical_preimage_is_null
#print axioms raw_polynomial_on_same_named_original_regular_source
#print axioms raw_whole_measurable_density_matches_original_window_polynomial
end RawCh30LiteralLiouville
