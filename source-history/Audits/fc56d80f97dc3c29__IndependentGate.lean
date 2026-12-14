import CannasHarness.Chapter30ActualOriginalRankOneDHVolume

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set Function Topology MeasureTheory Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualTopWedge
open CannasHarness.Smooth.Ch30ActualTransverseTube
open CannasHarness.Smooth.Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold

namespace IndependentGate

section Calibration
variable {K : Type} [Fintype K] [Unique K] [DecidableEq K]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

/-- A shifted *arbitrary-length* interval pulls back to exactly
its usual real length, in the literal marked dual measure. -/
theorem literal_marked_centered_dual_Icc_mass
    (c : CircleProductModel K→L[ℝ]ℝ) (a b : ℝ) :
    actualRankOneMarkedDualMeasure K ((actualRankOneOriginalCenteredDual c) ⁻¹' Icc a b) =
      ENNReal.ofReal (b-a) := by
  rw [←Measure.map_apply (actualRankOneOriginalCenteredDual c).continuous.measurable measurableSet_Icc,
    actual_rank_one_centered_dual_haar_to_volume,Real.volume_Icc]

#print axioms literal_marked_centered_dual_Icc_mass
end Calibration

section ActualOriginal
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualBasicBand Ch30ActualReferenceTopFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel (Fin 1)→L[ℝ]ℝ)] [BorelSpace (CircleProductModel (Fin 1)→L[ℝ]ℝ)]
local notation "K" => Fin 1
local notation "D" => CircleProductModel (Fin 1)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*3)
local notation "E₁" => ActualStandardLevelCoordinates ES TD
local notation "E₂" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)
local notation "I₁" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance literalRealClockDHCharts : ChartedSpace D (K→Circle) := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel (Fin 1)) (Fin 1→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel (Fin 1)→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel (Fin 1)→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "hR" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "Z" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "A" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "ν" => actualRankOneOriginalCenteredClock μ c

include hμ hω in
/-- The supplier transports on any original real Borel band with
the given actual regular/freeness scope, and is literally zero outside. -/
theorem literal_original_rank_one_free_band_lebesgue_density
    (η : LiouvilleMeasure (n:=3) w) {J : Set ℝ} (hJ : MeasurableSet J)
    (hR' : ν ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=3) μ)
    (hF : ∀ x : M,ν x∈J → ψ.stabilizer x=⊥) :
    ∃ g : ℝ→ℝ≥0∞, Measurable g ∧ (∀ t∉J,g t=0) ∧
      Measure.map ν (η.measure.restrict (ν ⁻¹' J)) = (volume:Measure ℝ).withDensity g := by
  let g := actualRankOneOriginalScalarFreeBandDensity hμ c hω hR' hF
  obtain ⟨hg,h⟩ := actual_original_rank_one_real_clock_free_band_measure hμ c hω hR' hF η hJ
  exact ⟨g,hg,actual_rank_one_scalar_free_band_density_off hμ c hω hR' hF,h⟩

include hμ hω hFree in
theorem literal_original_six_dimensional_real_DH_borel_integral
    (η : LiouvilleMeasure (n:=3) w) (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (α : Form E₁ Z 1), α.IsSmooth →
      (∀ (g : Circle) (z : Z) (v : E₁), Form.eval₁ α ((Act).action g z)
        ((show E₁→L[ℝ]E₁ from mfderiv I₁ I₁ ((Act).action g) z) v)=Form.eval₁ α z v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (β : Form E₂ Q 2), Form.exteriorDerivative α=Form.pullback p β ∧
        ∃ (ε : ℝ) (f : ℝ→ℝ), 0<ε ∧ Measurable f ∧ Integrable f volume ∧
          (Measure.map ν (η.measure.restrict (ν ⁻¹' Ioo (-ε) ε)) =
            (volume:Measure ℝ).withDensity (fun t=>ENNReal.ofReal (f t))) ∧
          ∀ (U : Set ℝ), MeasurableSet U → U⊆Ioo (-ε) ε →
            η.measure (ν ⁻¹' U)<(⊤:ℝ≥0∞) ∧
            (η.measure (ν ⁻¹' U)).toReal=∫ t in U,f t ∂volume := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  dsimp only
  intro α hS hI hN
  obtain ⟨β,_hβs,_hβc,hPB,_C,ε,_hr,f,hε,hMeas,hInt,_hf,_hOff,hMap,hBorel,_hPoint⟩ :=
    exists_actual_original_rank_one_real_DH_reference_density hμ c hω hFree η hP α hS hI hN
  exact ⟨β,hPB,ε,f,hε,hMeas,hInt,hMap,hBorel⟩

#print axioms literal_original_rank_one_free_band_lebesgue_density
#print axioms literal_original_six_dimensional_real_DH_borel_integral
end ActualOriginal
end IndependentGate
