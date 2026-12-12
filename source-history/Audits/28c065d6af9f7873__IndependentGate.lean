import CannasHarness.Chapter30ActualCoareaCanonicalBetaMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualSplitBetaRaw
open Ch30ActualPhaseCoarea Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n m : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "EU" => RealCoordinates (2*m)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

include hFirst in
theorem actual_fixed_clock_chart_has_literal_smooth_inverse (c : TD) :
    letI := W.levelChart μ c hμ hmul
    let O := actualCoareaSplitFibreOpen a c
    let V := actualCoareaSplitFibreImage W μ a c
    ∃ f : O≃ₜ V,
      (∀ z : O,(f z).val.val=a.symm (c,z.val)) ∧
      (∀ x : V,(f.symm x).val=(a x.val.val).2) ∧
      ContMDiff IK IK ∞ (fun z : O=>f z) ∧
      ContMDiff IK IK ∞ (fun x : V=>f.symm x) := by
  letI := W.levelChart μ c hμ hmul
  exact ⟨actualCoareaSplitFibreHomeomorph W μ a hFirst c,fun _=>rfl,fun _=>rfl,
    actual_coarea_split_fibre_homeomorph_smooth W μ hμ hmul a hFirst c,
    actual_coarea_split_fibre_homeomorph_inverse_smooth W μ hμ hmul a hFirst c⟩

variable {J : Type*} [Fintype J] [DecidableEq J]
  (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

include hFirst in
/-- The Borel measure here is literally the earlier
native-window beta measure. Neither a supplied chart comparison
nor an assumed scale for Haar is present. -/
theorem actual_fixed_clock_raw_slice_mass (c : TD)
    [MeasurableSpace (W.Level μ c)] [BorelSpace (W.Level μ c)] (hω : ψ.IsSymplectic w)
    (e : EU≃L[ℝ]KS) (p : W.Level μ c) (U : Opens (W.Level μ c))
    (hU : letI := W.levelChart μ c hμ hmul
      (U:Set (W.Level μ c))⊆(chartAt KS p).source)
    (A : Set (actualCoareaSplitFibreOpen a c)) (hA : MeasurableSet A)
    (hAU : actualCoareaSplitFibreLift W μ a hFirst c '' A ⊆ U) :
    letI := W.levelChart μ c hμ hmul
    letI := W.levelIsManifold μ c hμ hmul
    actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) e p U
      (actualCoareaSplitFibreLift W μ a hFirst c '' A) =
      ∫⁻ z in (Subtype.val : actualCoareaSplitFibreOpen a c→KS) '' A,
        actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z) ∂d.addHaar := by
  exact (actual_coarea_split_fibre_beta_mass_on_Borel_piece W μ hμ hmul a hFirst c d hω
    e p U hU A hA hAU).trans (actual_coarea_fixed_clock_reduced_measure_apply W μ hμ hmul a hFirst c d A hA)

include hFirst in
theorem actual_fixed_clock_raw_overlap_measure (c : TD)
    [MeasurableSpace (W.Level μ c)] [BorelSpace (W.Level μ c)] (hω : ψ.IsSymplectic w)
    (e : EU≃L[ℝ]KS) (p : W.Level μ c) (U : Opens (W.Level μ c))
    (hU : letI := W.levelChart μ c hμ hmul
      (U:Set (W.Level μ c))⊆(chartAt KS p).source) :
    letI := W.levelChart μ c hμ hmul
    letI := W.levelIsManifold μ c hμ hmul
    let O := actualCoareaSplitFibreOpen a c
    let F := actualCoareaSplitFibreLift W μ a hFirst c
    let ρ (z : KS) := actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z)
    Measure.map F ((Measure.comap (Subtype.val : O→KS) (d.addHaar.withDensity ρ)).restrict (F ⁻¹' U)) =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) e p U).restrict
        {x : W.Level μ c | x.val∈a.source} :=
  actual_coarea_split_fibre_beta_measure_on_native_overlap W μ hμ hmul a hFirst c d hω e p U hU

#print axioms actual_fixed_clock_chart_has_literal_smooth_inverse
#print axioms actual_fixed_clock_raw_slice_mass
#print axioms actual_fixed_clock_raw_overlap_measure
end CannasHarness.Smooth.Ch30ActualSplitBetaRaw
