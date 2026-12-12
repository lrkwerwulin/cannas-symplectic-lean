import CannasHarness.Chapter30ActualCoareaDensityMeasurable
import CannasHarness.Chapter30ActualPhaseFirstSectionTonelli

/-! The actual original moment pushforward on one injective native
Borel piece has the concrete phase-first density. No measurability
of an externally supplied family, rectangle assumption, degree
factor, or reduced-volume identity is imposed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]

def actualCoareaOriginalPhaseFirstDensity (U : Set (D×(TD×KS))) : TD→ℝ≥0∞ :=
  actualCoareaPhaseFirstMomentDensity b.addHaar d.addHaar
    (actualCoareaPhaseCoordinateDensity P hmul)
    (actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d) U

theorem actual_original_coarea_phase_first_density_measurable
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (p : M) (O : Set (D×(TD×KS))) (hO : IsOpen O)
    (hDom : O⊆actualCoareaProductDomain P a)
    (hStock : O⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source)
    (U : Set (D×(TD×KS))) (hU : MeasurableSet U) (hUO : U⊆O) :
    Measurable (actualCoareaOriginalPhaseFirstDensity W P a μ hμ hmul hFirst b d U) :=
  actual_coarea_phase_first_moment_density_measurable b.addHaar d.addHaar
    (actualCoareaPhaseCoordinateDensity P hmul) (actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d)
    U hU (actual_coarea_joint_density_borel_indicator W P a μ hμ hmul hFirst b d hω k p O hO hDom hStock U hU hUO)
    (actual_coarea_reduced_coordinate_density_ne_top W a μ hμ hmul hFirst d)

variable [MeasurableSpace M] [BorelSpace M]

theorem actual_original_moment_pushforward_eq_phase_first_on_piece
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (p : M) (O : Set (D×(TD×KS))) (hO : IsOpen O)
    (hDom : O⊆actualCoareaProductDomain P a) (hInj : InjOn (actualCoareaProductParam W P a) O)
    (hStock : O⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source)
    (U : Set (D×(TD×KS))) (hU : MeasurableSet U) (hUO : U⊆O) :
    Measure.map μ (η.measure.restrict (actualCoareaProductParam W P a '' U)) =
      ((actualCoareaContinuousDualBasis b).addHaar).withDensity
        (actualCoareaOriginalPhaseFirstDensity W P a μ hμ hmul hFirst b d U) := by
  have hm := actual_coarea_joint_density_borel_indicator W P a μ hμ hmul hFirst b d hω k p O hO
    hDom hStock U hU hUO
  ext V hV
  rw [withDensity_apply _ hV,
    actual_original_moment_pushforward_coarea_on_native_piece W P a μ hμ hmul hFirst b d
      η hω k p U hU (hUO.trans hDom) (hInj.mono hUO) (hUO.trans hStock) V hV]
  exact actual_coarea_phase_first_on_borel_clock_test
    b.addHaar (actualCoareaContinuousDualBasis b).addHaar d.addHaar
    (actualCoareaPhaseCoordinateDensity P hmul) (actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d)
    U hU hm (actual_coarea_reduced_coordinate_density_ne_top W a μ hμ hmul hFirst d) V hV

#print axioms actual_original_coarea_phase_first_density_measurable
#print axioms actual_original_moment_pushforward_eq_phase_first_on_piece
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
