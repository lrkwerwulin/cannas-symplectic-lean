import CannasHarness.Chapter30ActualFreeOriginalReducedLiouville

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualFreeReductionRaw
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseCoarea
open Ch30ActualBetaBorelGluing Ch30ActualCoarseBetaAgreement Ch30ActualPhaseHaar
open Ch30ActualFreeOriginalReduction CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IF" => 𝓘(ℝ,EF)
local notation "IS" => 𝓘(ℝ,ES)
local notation "Iμ" => 𝓘(ℝ,TD)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L" => ActualNativeFixedLevel μ c

variable [SecondCountableTopology M]

/-- The topology is the literal orbit quotient and the actual
slice anchor is smooth with invertible derivative and the
exact signed native reduction pullback. -/
theorem raw_actual_free_original_native_quotient_form
    (hR : ∀ x : L,Surjective (mfderiv IS Iμ μ x.val : ES→L[ℝ]TD))
    (hFree : ∀ x : L,ψ.stabilizer x.val=⊥) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    T2Space Q ∧ SecondCountableTopology Q ∧
      ∃ β : SymplecticForm EF Q,∀ P : ActualFreeOriginalQuotientPatch hμ c,
      letI := P.val.window.levelChart μ c hμ hᵐ
      letI := P.val.window.levelIsManifold μ c hμ hᵐ
      ∀ x∈P.val.carrier,
        IsLocalDiffeomorphAt 𝓘(ℝ,ActualStandardLevelCoordinates P.val.model TD) IF ∞
          (P.val.window.originalOrbitAnchor μ hμ c) x ∧
        Form.pullback (P.val.window.originalOrbitAnchor μ hμ c) β.form x =
          (actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c).form x := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  refine ⟨actual_free_original_quotient_t2 hμ c,actual_original_literal_orbit_second_countable μ hμ c,
    actualFreeOriginalReducedSymplectic hμ c hω hR hFree,?_⟩
  intro P x hx
  exact ⟨P.orbitAnchor_localDiffAt_of_mem hμ c hω hR hFree x hx,
    P.reducedSymplectic_pullback_at hμ c hω hR hFree x hx⟩

/-- The independent canonical beta measure itself has the
literal true Liouville chart law on every Borel target piece. -/
theorem raw_actual_free_quotient_canonical_is_reduced_Liouville
    (hR : ∀ x : L,Surjective (mfderiv IS Iμ μ x.val : ES→L[ℝ]TD))
    (hFree : ∀ x : L,ψ.stabilizer x.val=⊥) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∃ ν : LiouvilleMeasure (actualFreeOriginalReducedSymplectic hμ c hω hR hFree),
      ν.measure=actualCoareaOriginalRegularQuotientBeta hμ c hω hR ∧
      ∀ q : Q,∀ V : Set EF,MeasurableSet V → V⊆(chartAt EF q).target →
        ν.measure ((chartAt EF q).symm '' V) =
          ∫⁻ y in V,ENNReal.ofReal
            (liouvilleDensity (actualFreeOriginalReducedSymplectic hμ c hω hR hFree) q y)
            ∂(volume:Measure EF) := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let ν := actualFreeOriginalReducedLiouville hμ c hω hR hFree
  exact ⟨ν,rfl,ν.local_density⟩

variable [MeasurableSpace M] [BorelSpace M] [DecidableEq I]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

/-- Whole original free regular band, with the genuinely
smooth reduced Liouville density, no supplied coupling form. -/
theorem raw_actual_free_regular_band_original_Borel_liouville (η : LiouvilleMeasure w)
    (J : Set TD) (hJ : MeasurableSet J)
    (hR : ∀ x : M,μ x∈J → Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD))
    (hFree : ∀ x : M,μ x∈J → ψ.stabilizer x=⊥) (V : Set TD) (hV : MeasurableSet V) :
    Measure.map μ (η.measure.restrict (μ ⁻¹' J)) V =
      ∫⁻ u in V,actualFreeOriginalReducedLiouvilleBandDensity hμ hω
        (show μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ from hR) hFree u
        ∂(actualCoareaContinuousDualBasis bᵖ).addHaar := by
  have hR' : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ := hR
  have h := actual_original_free_regular_band_reduced_liouville_measure hμ hω hR' hFree η hJ
  rw [h.2,withDensity_apply _ hV]

#print axioms raw_actual_free_original_native_quotient_form
#print axioms raw_actual_free_quotient_canonical_is_reduced_Liouville
#print axioms raw_actual_free_regular_band_original_Borel_liouville
end CannasHarness.Smooth.Ch30ActualFreeReductionRaw
