import CannasHarness.Chapter30ActualToricConnectedRegularFiberOrbit
import CannasHarness.Chapter30ActualToricRegularStabilizerFree
import CannasHarness.Chapter30ActualToricAngularBorelDH

/-! The exact angular Borel identity may now use preconnectedness
of the original regular levels rather than a combined free and
single-orbit assumption. This is not a proof of preconnectedness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace CannasHarness.Smooth.Ch30ToricConnectedFiber
open Ch30ToricConditional Ch30ToricRegularFreeness Ch30ToricAngular
open Ch30CriticalTarget Ch30ActualAffineSupport Ch30ActualPhaseCoarea Ch30ActualSliceLevelAtlas
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "IT" => 𝓘(ℝ,TD)
local notation "VR" => (I→ℝ)
local instance stockToricFiberDHAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (hω : ψ.IsSymplectic w)

include hμ hω in
/-- In the same original band regularity plus genuine fiber
preconnectedness produces one orbit; actual effectiveness then
makes that orbit free. No measure or orbit-fiber witness is given. -/
theorem actual_toric_preconnected_effective_regular_band_free_single_orbits
    {J : Set TD} (hn : Fintype.card I=n)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ)
    (hConn : ∀ c∈J,IsPreconnected (μ ⁻¹' ({c}:Set TD))) :
    ActualToricFreeSingleOrbitsOn ψ μ J := by
  intro p hp
  have hAll (z : ActualNativeFixedLevel μ (μ p)) :
      Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD) :=
    hReg (show μ z.val∈J from z.property.symm ▸ hp)
  refine ⟨actual_toric_effective_regular_original_stabilizer_eq_bot μ hμ p hn (hReg hp) hEff,?_⟩
  intro x hx
  exact actual_toric_preconnected_regular_original_level_one_orbit μ hμ (μ p) hω hn hAll
    (hConn (μ p) hp) ⟨p,rfl⟩ ⟨x,hx⟩

local notation "J" => (actualMomentCriticalValueSet (E:=ER) μ)ᶜ
local notation "Δ" => range (actualToricOriginalAngularMoment μ)
variable [Nonempty M] [SecondCountableTopology M] [DecidableEq I]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ hω in
/-- True whole original Borel measure. Only fiber preconnectedness
on the actual regular values is assumed, not at singular values.
Effectiveness discharges the earlier free-orbit hypothesis. -/
theorem actual_toric_proper_effective_preconnected_regular_fibers_angular_DH
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n) (hP : IsProperMap μ)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hConn : ∀ c∈J,IsPreconnected (μ ⁻¹' ({c}:Set TD))) :
    duistermaatHeckmanMeasure η (actualToricOriginalAngularMoment μ)=
      ENNReal.ofReal (actualToricBookAngleScale^n) • (volume : Measure VR).restrict Δ :=
  actual_toric_proper_original_angular_DH_Borel μ hμ hω η hn hP
    (actual_toric_original_kernel_finite_of_effective (ψ:=ψ) hEff)
    (actual_toric_preconnected_effective_regular_band_free_single_orbits μ hμ hω hn hEff
      (actual_toric_original_regular_value_band_regular_preimage (n:=n) μ) hConn)

variable [CompactSpace M]
include hμ hω in
/-- Compact volume with the original angular normalization
and the explicit remaining actual regular-fiber hypothesis. -/
theorem actual_toric_compact_effective_preconnected_regular_fibers_angular_volume
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hConn : ∀ c∈J,IsPreconnected (μ ⁻¹' ({c}:Set TD))) :
    η.measure univ<(⊤:ℝ≥0∞) ∧ (η.measure univ).toReal =
      actualToricBookAngleScale^n * ((volume : Measure VR) Δ).toReal :=
  actual_toric_compact_effective_original_angular_volume μ hμ hω η hn hEff
    (actual_toric_preconnected_effective_regular_band_free_single_orbits μ hμ hω hn hEff
      (actual_toric_original_regular_value_band_regular_preimage (n:=n) μ) hConn)

#print axioms actual_toric_preconnected_effective_regular_band_free_single_orbits
#print axioms actual_toric_proper_effective_preconnected_regular_fibers_angular_DH
#print axioms actual_toric_compact_effective_preconnected_regular_fibers_angular_volume
end CannasHarness.Smooth.Ch30ToricConnectedFiber
