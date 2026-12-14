import CannasHarness.Chapter30ActualMomentCriticalValueHaarNull
import CannasHarness.Chapter30ActualLiteralLiouvilleWholeAC
import Mathlib.Topology.Maps.Proper.Basic

/-! The closed set of actual proper torus critical values is null
for full-dimensional additive Haar. Its original DH mass is
zero exactly for finite global kernel; in the infinite case
ALL original mass lies there. A fiber containing a critical
point is treated as a critical VALUE even if it also contains
regular points. No new global polynomial claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30CriticalTarget
open Ch30DirectRegularSource Ch30FiniteCyclicNull Ch30ActualAffineSupport Ch30LiteralLiouville
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel K
local notation "T" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,TD)
local instance originalCriticalValueStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

theorem actual_proper_moment_critical_value_set_closed [FiniteDimensional ℝ E]
    (μ : M→TD) (hS : ContMDiff IE IT ∞ μ) (hP : IsProperMap μ) :
    IsClosed (actualMomentCriticalValueSet (E:=E) μ) := by
  have hOpen := actual_native_regular_source_open μ hS
  exact hP.isClosedMap _ hOpen.isClosed_compl

section Regular
variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

theorem actual_original_proper_regular_moment_values_open_dense
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (μ : M→TD)
    (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    IsOpen (actualMomentCriticalValueSet (E:=E) μ)ᶜ ∧ Dense (actualMomentCriticalValueSet (E:=E) μ)ᶜ := by
  let C := actualMomentCriticalValueSet (E:=E) μ
  have hc : ν C=0 := actual_original_moment_critical_values_haar_null ψ w μ hμ ν
  refine ⟨(actual_proper_moment_critical_value_set_closed μ hμ.smooth hP).isOpen_compl,?_⟩
  apply dense_iff_inter_open.2
  intro U hU hN
  by_contra h
  have hSub : U⊆C := by
    intro q hq
    by_contra hn
    exact h ⟨q,hq,hn⟩
  exact (not_lt_of_ge ((measure_mono hSub).trans_eq hc)) (hU.measure_pos ν hN)
end Regular

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (RealCoordinates (2*n)) X] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ X]
local notation "EA" => RealCoordinates (2*n)
local notation "IA" => 𝓘(ℝ,EA)

theorem actual_infinite_kernel_critical_values_eq_range
    (ψ : SmoothAction D T EA X) (w : SymplecticForm EA X) (μ : X→TD)
    (hμ : IsMomentMap ψ w μ) (hInf : ¬Finite (actualGlobalSmoothActionKernel ψ)) :
    actualMomentCriticalValueSet (E:=EA) μ=range μ := by
  have hK : actualCommonInfinitesimalStabilizer ψ≠⊥ :=
    fun h=>hInf ((actual_stock_finite_global_kernel_iff_zero_common_jet ψ).mpr h)
  obtain ⟨v,hV,hN⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hZero := (actual_mem_common_infinitesimal_stabilizer ψ v).mp hV
  ext y
  constructor
  · rintro ⟨p,_hp,e⟩
    exact ⟨p,e⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p,(actual_pointwise_moment_rankloss_iff_nonzero_fundamental_zero ψ w μ hμ p).mpr
      ⟨v,hN,hZero p⟩,rfl⟩

variable [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

theorem actual_original_proper_infinite_kernel_all_dh_mass_on_critical_values
    (ψ : SmoothAction D T EA X) (w : SymplecticForm EA X) (η : LiouvilleMeasure w) (μ : X→TD)
    (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ) (hInf : ¬Finite (actualGlobalSmoothActionKernel ψ)) :
    duistermaatHeckmanMeasure η μ (actualMomentCriticalValueSet (E:=EA) μ)=η.measure univ := by
  have he := actual_infinite_kernel_critical_values_eq_range ψ w μ hμ hInf
  rw [he,duistermaatHeckmanMeasure,
    Measure.map_apply hμ.smooth.continuous.measurable hP.isClosedMap.isClosed_range.measurableSet,
    preimage_range]

variable [Nonempty X] [PreconnectedSpace X] [SecondCountableTopology X]

/-- Sharp boundary for the original DH measure, using the actual
closed critical VALUE set, not just the image of a source-null
set under a possibly noninjective measurable map. -/
theorem actual_original_proper_liouville_DH_critical_values_null_iff_finite_kernel
    (ψ : SmoothAction D T EA X) (w : SymplecticForm EA X) (η : LiouvilleMeasure w)
    (μ : X→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    duistermaatHeckmanMeasure η μ (actualMomentCriticalValueSet (E:=EA) μ)=0 ↔
      Finite (actualGlobalSmoothActionKernel ψ) := by
  constructor
  · intro he
    by_contra hn
    rw [actual_original_proper_infinite_kernel_all_dh_mass_on_critical_values ψ w η μ hμ hP hn] at he
    exact actual_original_liouville_nonzero w η (Measure.measure_univ_eq_zero.mp he)
  · intro hF
    exact ((actual_original_liouville_whole_DH_ac_iff_finite_kernel ψ w η μ hμ ν).mpr hF)
      (actual_original_moment_critical_values_haar_null ψ w μ hμ ν)

theorem actual_original_proper_finite_kernel_DH_eq_regular_value_restriction
    (ψ : SmoothAction D T EA X) (w : SymplecticForm EA X) (η : LiouvilleMeasure w)
    (μ : X→TD) (hμ : IsMomentMap ψ w μ) (hP : IsProperMap μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] (hF : Finite (actualGlobalSmoothActionKernel ψ)) :
    (duistermaatHeckmanMeasure η μ).restrict (actualMomentCriticalValueSet (E:=EA) μ)ᶜ =
      duistermaatHeckmanMeasure η μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change duistermaatHeckmanMeasure η μ ((actualMomentCriticalValueSet (E:=EA) μ)ᶜ)ᶜ=0
  rw [compl_compl]
  exact (actual_original_proper_liouville_DH_critical_values_null_iff_finite_kernel ψ w η μ hμ hP ν).mpr hF

#print axioms actual_proper_moment_critical_value_set_closed
#print axioms actual_original_proper_regular_moment_values_open_dense
#print axioms actual_infinite_kernel_critical_values_eq_range
#print axioms actual_original_proper_infinite_kernel_all_dh_mass_on_critical_values
#print axioms actual_original_proper_liouville_DH_critical_values_null_iff_finite_kernel
#print axioms actual_original_proper_finite_kernel_DH_eq_regular_value_restriction
end CannasHarness.Smooth.Ch30CriticalTarget
