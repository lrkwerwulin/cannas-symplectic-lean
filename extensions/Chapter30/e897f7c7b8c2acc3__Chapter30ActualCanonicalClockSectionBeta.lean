import CannasHarness.Chapter30ActualPhaseProductWeightedSections
import CannasHarness.Chapter30ActualCoareaCanonicalBetaMeasure
import CannasHarness.Chapter30ActualSaturatedSplitFootprint

/-! For the actual fixed split and Borel footprint, the inner
integral is the total of a genuine measure on the existing
native level, not an auxiliary volume number. On every native
stock window it restricts to the prior canonical beta measure
on exactly the actual slice section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualReducedBeta
open Ch30ActualIsotropyBetaRefinement Ch30ActualCoarseBetaAgreement

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n m : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
local notation "EU" => RealCoordinates (2*m)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2))
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {J : Type*} [Fintype J] [DecidableEq J]

def actualCoareaClockSliceFilter (A : Set Z) (c : TD) : Set (actualCoareaSplitFibreOpen a c) :=
  (Subtype.val : actualCoareaSplitFibreOpen a c→KS) ⁻¹' actualCoareaFixedClockSection A c

def actualCoareaClockSliceImage (A : Set Z) (c : TD) : Set (W.Level μ c) :=
  actualCoareaSplitFibreLift W μ a hFirst c '' actualCoareaClockSliceFilter a A c

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
include hFirst in
/-- The original footprint's coordinate section maps onto
exactly the selected Borel part of the literal level. -/
theorem actual_coarea_saturated_clock_slice_image (A : Set M)
    (hSplit : actualCoareaSaturatedSlice W A⊆a.source) (c : TD) :
    actualCoareaClockSliceImage W μ a hFirst (actualCoareaSaturatedCoordinates W a A) c =
      (Subtype.val : W.Level μ c→X) ⁻¹' actualCoareaSaturatedSlice W A := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hy : (c,z.val)∈actualCoareaSaturatedCoordinates W a A := hz
    exact hy.2
  · intro hp
    have hs : p.val∈a.source := hSplit hp
    let y := a p.val
    have hFirstC : y.1=c := (hFirst _ hs).trans p.property
    have he : (c,y.2)=y := Prod.ext hFirstC.symm rfl
    have ht : (c,y.2)∈a.target :=
      (congrArg (fun z : Z=>z∈a.target) he).mpr (a.map_source hs)
    let z : actualCoareaSplitFibreOpen a c := ⟨y.2,ht⟩
    have ht' : a.symm (c,y.2)=p.val :=
      (congrArg (a.symm : Z→X) he).trans (a.left_inv hs)
    have hsel : a.symm (c,y.2)∈actualCoareaSaturatedSlice W A :=
      (congrArg (fun v : X=>v∈actualCoareaSaturatedSlice W A) ht').mpr hp
    exact ⟨z,⟨ht,hsel⟩,Subtype.ext ht'⟩

include hμ hmul hFirst in
/-- The level is the literal level in the original slice,
equipped with its original inherited Borel sets. -/
def actualCoareaCanonicalClockSectionMeasure (d : Basis J ℝ KS) (A : Set Z) (c : TD) :
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    Measure (W.Level μ c) :=
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  Measure.map (actualCoareaSplitFibreLift W μ a hFirst c)
    ((actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d).restrict
      (actualCoareaClockSliceFilter a A c))

variable [MeasurableSpace (D→L[ℝ]ℝ)]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X] in
theorem actual_coarea_clock_slice_filter_borel (A : Set Z) (hA : MeasurableSet A) (c : TD) :
    MeasurableSet (actualCoareaClockSliceFilter a A c) :=
  measurable_subtype_coe (actual_coarea_fixed_clock_section_borel A hA c)

include hμ hmul hFirst in
theorem actual_coarea_canonical_clock_section_total (d : Basis J ℝ KS) (A : Set Z)
    (hA : MeasurableSet A) (hTarget : A⊆a.target) (c : TD) :
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    actualCoareaCanonicalClockSectionMeasure W μ hμ hmul a hFirst d A c univ =
      ∫⁻ z in actualCoareaFixedClockSection A c,
        actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z) ∂d.addHaar := by
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  letI : BorelSpace (W.Level μ c) := ⟨rfl⟩
  let O := actualCoareaSplitFibreOpen a c
  let f := actualCoareaSplitFibreLift W μ a hFirst c
  let C := actualCoareaClockSliceFilter a A c
  let ν := actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d
  have hF : Measurable f :=
    (actual_coarea_split_fibre_lift_isOpenEmbedding W μ a hFirst c).continuous.measurable
  have hC : MeasurableSet C := actual_coarea_clock_slice_filter_borel a A hA c
  have hEq : (Subtype.val : O→KS) '' C=actualCoareaFixedClockSection A c := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hz
      have hzO : z∈O := hTarget hz
      exact ⟨⟨z,hzO⟩,hz,rfl⟩
  change Measure.map f (ν.restrict C) univ=_
  rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [actual_coarea_fixed_clock_reduced_measure_apply W μ hμ hmul a hFirst c d C hC,hEq]

include hμ hmul hFirst in
/-- This comparison is to the actual canonical beta chart
measure on the same original level. It does not require the
whole slice section to fit in one stock chart. -/
theorem actual_coarea_canonical_clock_section_restrict_eq (d : Basis J ℝ KS)
    (A : Set Z) (hA : MeasurableSet A) (c : TD) (hω : ψ.IsSymplectic w)
    (e : EU≃L[ℝ]KS) (p : W.Level μ c) (U : Opens (W.Level μ c))
    (hU : letI := W.levelChart μ c hμ hmul
      (U:Set (W.Level μ c))⊆(chartAt KS p).source) :
    letI := W.levelChart μ c hμ hmul
    letI := W.levelIsManifold μ c hμ hmul
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    (actualCoareaCanonicalClockSectionMeasure W μ hμ hmul a hFirst d A c).restrict U =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) e p U).restrict
        (actualCoareaClockSliceImage W μ a hFirst A c) := by
  letI := W.levelChart μ c hμ hmul
  letI := W.levelIsManifold μ c hμ hmul
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  letI : BorelSpace (W.Level μ c) := ⟨rfl⟩
  let f := actualCoareaSplitFibreLift W μ a hFirst c
  let C := actualCoareaClockSliceFilter a A c
  let E := actualCoareaClockSliceImage W μ a hFirst A c
  let L := actualCoareaSplitFibreImage W μ a c
  let ν := actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d
  let ξ := actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) e p U
  have hF : MeasurableEmbedding f :=
    (actual_coarea_split_fibre_lift_isOpenEmbedding W μ a hFirst c).measurableEmbedding
  have hC : MeasurableSet C := actual_coarea_clock_slice_filter_borel a A hA c
  have hE : MeasurableSet E := hF.measurableSet_image.mpr hC
  have hEU : E⊆L := by
    rintro _ ⟨z,_,rfl⟩
    exact a.map_target z.property
  have hEq : f ⁻¹' E=C := hF.injective.preimage_image C
  have hm : Measure.map f (ν.restrict C)=(Measure.map f ν).restrict E := by
    rw [Measure.restrict_map hF.measurable hE,hEq]
  have hU₀ := U.isOpen.measurableSet
  have hBridge := actual_coarea_split_fibre_beta_measure_on_native_overlap W μ hμ hmul a hFirst c d hω e p U hU
  change Measure.map f (ν.restrict (f ⁻¹' U)) = ξ.restrict L at hBridge
  change (Measure.map f (ν.restrict C)).restrict U=ξ.restrict E
  calc
    _ = ((Measure.map f ν).restrict E).restrict U := by rw [hm]
    _ = ((Measure.map f ν).restrict U).restrict E := by
      rw [Measure.restrict_restrict hU₀,Measure.restrict_restrict hE,inter_comm]
    _ = ξ.restrict E := by
      rw [Measure.restrict_map hF.measurable hU₀,hBridge,Measure.restrict_restrict hE,
        inter_eq_left.mpr hEU]

#print axioms actual_coarea_saturated_clock_slice_image
#print axioms actualCoareaCanonicalClockSectionMeasure
#print axioms actual_coarea_canonical_clock_section_total
#print axioms actual_coarea_canonical_clock_section_restrict_eq
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
