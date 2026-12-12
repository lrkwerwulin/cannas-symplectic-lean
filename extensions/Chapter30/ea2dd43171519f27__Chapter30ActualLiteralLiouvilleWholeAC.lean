import CannasHarness.Chapter30ActualLiteralLiouvilleSupport
import CannasHarness.Chapter30ActualFiniteKernelWholePushforwardAC
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Literal Definition 30.1/30.2 specialization. All source support and
nonzero hypotheses of the sharp ACTUAL whole AC criterion are proved
for the original symplectic Liouville measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30LiteralLiouville
open Ch30DirectRegularSource Ch30FiniteCyclicNull Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {I : Type} [Fintype I] {M : Type*}
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "D" => CircleProductModel I
local notation "T" => (I→Circle)
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)
local notation "IE" => 𝓘(ℝ,E)
local instance originalVolumeWholeStockAtlas : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

omit [BorelSpace M] in
theorem actual_original_liouville_finite_kernel_critical_source_null
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (hFin : Finite (actualGlobalSmoothActionKernel ψ)) :
    η.measure {p | ¬Surjective (mfderiv IE 𝓘(ℝ,TD) μ p : E→L[ℝ]TD)}=0 := by
  exact actual_stock_finite_kernel_critical_source_null_via_finite_cycles ψ w μ hμ η.measure volume
    (actual_original_liouville_native_chart_haar_ac w η) hFin

variable [Nonempty M] [MeasurableSpace (CircleProductModel I →L[ℝ] ℝ)]
  [BorelSpace (CircleProductModel I →L[ℝ] ℝ)]

/-- The ORIGINAL book measure, not an abstract chart-AC input.
Neither nonzero source nor critical-source null is a premise. -/
theorem actual_original_liouville_whole_DH_ac_iff_finite_kernel
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (ν : Measure TD) [Measure.IsAddHaarMeasure ν] :
    duistermaatHeckmanMeasure η μ ≪ ν ↔ Finite (actualGlobalSmoothActionKernel ψ) :=
  actual_stock_whole_moment_pushforward_ac_iff_finite_kernel_via_cycles ψ w μ hμ η.measure
    (actual_original_liouville_nonzero w η) volume
    (actual_original_liouville_native_chart_haar_ac w η) ν

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Preserve the same actual source when reading the book moment in
any chosen genuine linear coordinates. Haar is transported by the
actual inverse, not identified with a guessed normalization. -/
theorem actual_original_liouville_whole_DH_in_linear_coordinates_ac_iff_finite_kernel
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (e : TD ≃L[ℝ] F) (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    duistermaatHeckmanMeasure η (e ∘ μ) ≪ ν ↔ Finite (actualGlobalSmoothActionKernel ψ) := by
  let nu0 : Measure TD := Measure.map e.symm ν
  letI : Measure.IsAddHaarMeasure nu0 := e.symm.isAddHaarMeasure_map ν
  let m : Measure TD := duistermaatHeckmanMeasure η μ
  have hAC := actual_original_liouville_whole_DH_ac_iff_finite_kernel ψ w η μ hμ nu0
  have he : Measurable (e : TD→F) := e.continuous.measurable
  have hE : Measurable (e.symm : F→TD) := e.symm.continuous.measurable
  have hMap : duistermaatHeckmanMeasure η (e ∘ μ)=Measure.map e m :=
    (Measure.map_map he hμ.smooth.continuous.measurable).symm
  have hFwd : (e : TD→F) ∘ (e.symm : F→TD)=id := funext e.apply_symm_apply
  have hBack : (e.symm : F→TD) ∘ (e : TD→F)=id := funext e.symm_apply_apply
  rw [hMap]
  constructor
  · intro h
    have h' := e.symm.toHomeomorph.measurableEmbedding.absolutelyContinuous_map h
    change Measure.map e.symm (Measure.map e m) ≪ nu0 at h'
    rw [Measure.map_map hE he,hBack,Measure.map_id] at h'
    exact hAC.mp h'
  · intro h
    have h' := e.toHomeomorph.measurableEmbedding.absolutelyContinuous_map (hAC.mpr h)
    change Measure.map e m ≪ Measure.map e (Measure.map e.symm ν) at h'
    rwa [Measure.map_map he hE,hFwd,Measure.map_id] at h'

#print axioms actual_original_liouville_finite_kernel_critical_source_null
#print axioms actual_original_liouville_whole_DH_ac_iff_finite_kernel
#print axioms actual_original_liouville_whole_DH_in_linear_coordinates_ac_iff_finite_kernel
end CannasHarness.Smooth.Ch30LiteralLiouville
