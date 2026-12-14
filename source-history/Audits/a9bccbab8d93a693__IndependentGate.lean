import CannasHarness.Chapter30ActualProperDHCriticalValues

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 75000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30CriticalTarget.Raw
open Ch30ActualAffineSupport Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (RealCoordinates 6) M] [IsManifold 𝓘(ℝ,RealCoordinates 6) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
local notation "D" => CircleProductModel (Fin 2)
local notation "G" => (Fin 2→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ER" => RealCoordinates 6
local notation "IE" => 𝓘(ℝ,ER)
local notation "IT" => 𝓘(ℝ,TD)
local instance auditWallStockAtlas : ChartedSpace D G := standardCircleProductChartedSpace (Fin 2)

variable (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2→Circle) (RealCoordinates 6) M)
  (w : SymplecticForm (RealCoordinates 6) M) (η : LiouvilleMeasure (n:=3) w)
  (μ : M→(CircleProductModel (Fin 2)→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ)
private def rawOriginalBadValues (f : M→TD) : Set TD :=
  {a : TD | ∃ p : M, f p=a ∧ ¬Surjective (mfderiv IE IT f p : ER→L[ℝ]TD)}
local notation "Bad" => rawOriginalBadValues μ

omit [T2Space M] [IsManifold 𝓘(ℝ,RealCoordinates 6) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)] in
private theorem raw_bad_eq_critical_values : Bad=actualMomentCriticalValueSet (E:=RealCoordinates 6) μ :=
  Set.ext fun _=>⟨fun ⟨p,hp,hn⟩=>⟨p,hn,hp⟩,fun ⟨p,hn,hp⟩=>⟨p,hp,hn⟩⟩

include hμ hP

/-- A true rank-two original moment map in real dimension six.
The bad set is spelled out using existence of at least one
critical preimage, with no assumption on the other preimages. -/
theorem raw_finite_kernel_original_critical_value_mass_and_restriction
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] (hF : Finite (actualGlobalSmoothActionKernel ψ)) :
    IsClosed Bad ∧ ν Bad=0 ∧ duistermaatHeckmanMeasure η μ Bad=0 ∧
      (duistermaatHeckmanMeasure η μ).restrict Badᶜ=duistermaatHeckmanMeasure η μ := by
  let A := actualMomentCriticalValueSet (E:=RealCoordinates 6) μ
  have h : IsClosed A ∧ ν A=0 ∧ duistermaatHeckmanMeasure η μ A=0 ∧
      (duistermaatHeckmanMeasure η μ).restrict Aᶜ=duistermaatHeckmanMeasure η μ := by
    refine ⟨actual_proper_moment_critical_value_set_closed (K:=Fin 2) (E:=RealCoordinates 6) μ hμ.smooth hP,
      actual_original_moment_critical_values_haar_null (K:=Fin 2) (E:=RealCoordinates 6) ψ w μ hμ ν,?_,?_⟩
    · exact (actual_original_proper_liouville_DH_critical_values_null_iff_finite_kernel
        (K:=Fin 2) (n:=3) (X:=M) ψ w η μ hμ hP ν).mpr hF
    · exact actual_original_proper_finite_kernel_DH_eq_regular_value_restriction
        (K:=Fin 2) (n:=3) (X:=M) ψ w η μ hμ hP ν hF
  have he : A=Bad := (raw_bad_eq_critical_values (μ:=μ)).symm
  exact he ▸ h

omit [PreconnectedSpace M] [SecondCountableTopology M] in
theorem raw_infinite_kernel_original_critical_values_carry_all_positive_DH_mass
    (hF : ¬Finite (actualGlobalSmoothActionKernel ψ)) :
    Bad=range μ ∧ duistermaatHeckmanMeasure η μ Bad=η.measure univ ∧
      duistermaatHeckmanMeasure η μ Bad≠0 := by
  let A := actualMomentCriticalValueSet (E:=RealCoordinates 6) μ
  have h₁ : A=range μ :=
    actual_infinite_kernel_critical_values_eq_range (K:=Fin 2) (n:=3) (X:=M) ψ w μ hμ hF
  have h₂ : duistermaatHeckmanMeasure η μ A=η.measure univ :=
    actual_original_proper_infinite_kernel_all_dh_mass_on_critical_values
      (K:=Fin 2) (n:=3) (X:=M) ψ w η μ hμ hP hF
  have h₃ : duistermaatHeckmanMeasure η μ A≠0 := by
    intro h0
    have hz : η.measure univ=0 := h₂.symm.trans h0
    have hη : η.measure ≠ 0 := actual_original_liouville_nonzero (n:=3) (M:=M) w η
    exact hη ((Measure.measure_univ_eq_zero (μ:=η.measure)).mp hz)
  have he : A=Bad := (raw_bad_eq_critical_values (μ:=μ)).symm
  exact he ▸ (show A=range μ ∧ duistermaatHeckmanMeasure η μ A=η.measure univ ∧
    duistermaatHeckmanMeasure η μ A≠0 from ⟨h₁,h₂,h₃⟩)

#print axioms raw_finite_kernel_original_critical_value_mass_and_restriction
#print axioms raw_infinite_kernel_original_critical_values_carry_all_positive_DH_mass
end CannasHarness.Smooth.Ch30CriticalTarget.Raw
