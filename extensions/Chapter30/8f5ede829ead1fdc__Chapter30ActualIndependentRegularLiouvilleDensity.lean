import CannasHarness.Chapter30ActualLiouvilleLocalFiniteness
import CannasHarness.Chapter30ActualRegularSourcePushforwardAC
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! An independently calculated nonnegative measurable density
for the actual regular-source Liouville pushforward. The proof uses
the upstairs chart density and full-rank derivative, not a comparison
measure, deck factor or a supplied density. Pushforward is s-finite;
it is not implicitly assumed to be locally finite or σ-finite. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open Ch30DirectRegularSource Ch30LiteralLiouville

variable {n : ℕ} {P F : Type*} [TopologicalSpace P] [ChartedSpace (RealCoordinates (2*n)) P]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ P] [MeasurableSpace P] [BorelSpace P]
  [SecondCountableTopology P] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,F)

/-- No normalizing comparison to another measure and no assumption
that a regular point does not share its value with a critical point. -/
theorem actual_native_regular_Liouville_pushforward_density
    (w : SymplecticForm ES P) (η : LiouvilleMeasure w)
    (f : P→F) (hf : ContMDiff IE IF ∞ f) (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    ∃ ρ : F→ℝ≥0∞,Measurable ρ ∧
      Measure.map f (η.measure.restrict (actualNativeRegularSource (E:=ES) f))=ν.withDensity ρ := by
  let μ := Measure.map f (η.measure.restrict (actualNativeRegularSource (E:=ES) f))
  letI : IsLocallyFiniteMeasure η.measure := actual_native_Liouville_locally_finite w η
  letI : SigmaFinite η.measure := inferInstance
  letI : SFinite μ := inferInstance
  letI : ProperSpace F := FiniteDimensional.proper ℝ F
  letI : SigmaFinite ν := inferInstance
  have hAC : μ≪ν := actual_native_regular_source_pushforward_ac
    f hf η.measure volume (actual_original_liouville_native_chart_haar_ac w η) ν
  refine ⟨μ.rnDeriv ν,Measure.measurable_rnDeriv _ _,?_⟩
  change μ=ν.withDensity (μ.rnDeriv ν)
  exact (Measure.haveLebesgueDecomposition_add μ ν).trans
    (by rw [Measure.singularPart_eq_zero_of_ac hAC,zero_add])

/-- If the actual native derivative is everywhere surjective,
the independently obtained density is for the whole original
Liouville pushforward, not just the regular-source restriction. -/
theorem actual_native_submersion_Liouville_pushforward_density
    (w : SymplecticForm ES P) (η : LiouvilleMeasure w)
    (f : P→F) (hf : ContMDiff IE IF ∞ f)
    (hR : ∀ p : P,Surjective (mfderiv IE IF f p : ES→L[ℝ]F))
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    ∃ ρ : F→ℝ≥0∞,Measurable ρ ∧ Measure.map f η.measure=ν.withDensity ρ := by
  have he : actualNativeRegularSource (E:=ES) f=univ := by
    ext p
    exact ⟨fun _=>mem_univ p,fun _=>hR p⟩
  simpa only [he,Measure.restrict_univ] using
    actual_native_regular_Liouville_pushforward_density w η f hf ν

#print axioms actual_native_regular_Liouville_pushforward_density
#print axioms actual_native_submersion_Liouville_pushforward_density
end CannasHarness.Smooth.Ch30IndependentUpstairsDensity
