import CannasHarness.Chapter30ActualCoareaReducedBasisFrame

/-! The actual fixed-clock slice measure occurring inside the
phase-first formula equals the canonical native beta measure on
their entire matching open. The calculation is for the literal
level atlas before the quotient: no stabilizer divisor occurs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualReducedBeta
open Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n m : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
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
  {J : Type*} [Fintype J] [DecidableEq J]

include hμ hmul hFirst in
/-- The measure on the actual open slice: the density in the
coarea formula against the exact Haar measure of its basis. -/
def actualCoareaFixedClockReducedMeasure (c : TD) (d : Basis J ℝ KS) : Measure (actualCoareaSplitFibreOpen a c) :=
  Measure.comap (Subtype.val : actualCoareaSplitFibreOpen a c→KS)
    (d.addHaar.withDensity (fun z=>actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z)))

include hμ hmul hFirst in
theorem actual_coarea_fixed_clock_reduced_measure_apply (c : TD) (d : Basis J ℝ KS)
    (A : Set (actualCoareaSplitFibreOpen a c)) (hA : MeasurableSet A) :
    actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d A =
      ∫⁻ z in (Subtype.val : actualCoareaSplitFibreOpen a c→KS) '' A,
        actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z) ∂d.addHaar := by
  let f : actualCoareaSplitFibreOpen a c→KS := Subtype.val
  let ρ (z : KS) := actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z)
  have hE : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe (actualCoareaSplitFibreOpen a c).isOpen.measurableSet
  change (Measure.comap f (d.addHaar.withDensity ρ)) A = ∫⁻ z in f '' A,ρ z ∂d.addHaar
  exact (hE.comap_apply _ _).trans (withDensity_apply _ (hE.measurableSet_image.mpr hA))

include hμ hmul hFirst in
theorem actual_coarea_split_fibre_beta_mass_on_Borel_piece (c : TD) (d : Basis J ℝ KS)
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
      actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d A := by
  letI := W.levelChart μ c hμ hmul
  letI := W.levelIsManifold μ c hμ hmul
  let F := actualCoareaSplitFibreLift W μ a hFirst c
  let O := actualCoareaSplitFibreOpen a c
  let A₀ := (Subtype.val : O→KS) '' A
  let β := actualOriginalWindowBeta hω μ hμ hmul W c
  obtain ⟨k⟩ := exists_actual_coarea_reduced_frame_order d e
  let E := actualCoareaReducedBasisFrame d k
  let T := E ⁻¹' A₀
  let j := actualCoareaEuclideanReducedParam W μ a hFirst c p d k
  let ρ (z : KS) := actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d (c,z)
  have hSub := MeasurableEmbedding.subtype_coe O.isOpen.measurableSet
  have hFA : MeasurableSet (F '' A) :=
    (actual_coarea_split_fibre_lift_isOpenEmbedding W μ a hFirst c).measurableEmbedding.measurableSet_image.mpr hA
  have hA₀ : MeasurableSet A₀ := hSub.measurableSet_image.mpr hA
  have hT : MeasurableSet T := E.continuous.measurable hA₀
  have hUse (x : EU) (hx : x∈T) : E x∈O := by
    obtain ⟨z,_,he⟩ := hx
    exact he ▸ z.property
  have hFun (x : EU) (hx : x∈T) : j x=F ⟨E x,hUse x hx⟩ :=
    actual_coarea_total_split_fibre_lift_apply W μ a hFirst c p ⟨E x,hUse x hx⟩
  have hImage : j '' T=F '' A := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx₀ : E x∈A₀ := hx
      obtain ⟨z,hz,he⟩ := hx₀
      have hze : (⟨E x,hUse x hx⟩ : O)=z := Subtype.ext he.symm
      exact ⟨z,hz,(congrArg F hze.symm).trans (hFun x hx).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,hx⟩ := E.surjective z.val
      have hTx : x∈T := ⟨z,hz,hx.symm⟩
      exact ⟨x,hTx,(hFun x hTx).trans (congrArg F (Subtype.ext hx))⟩
  have hInj : InjOn j T := by
    intro x hx y hy he
    apply E.injective
    have hI := (actual_coarea_split_fibre_lift_isOpenEmbedding W μ a hFirst c).injective
    exact congrArg Subtype.val (hI ((hFun x hx).symm.trans (he.trans (hFun y hy))))
  have hTIm : j '' T⊆U := by simpa only [hImage] using hAU
  have hMT : MeasurableSet (j '' T) := by simpa only [hImage] using hFA
  have hm := actual_beta_native_window_mass_of_Borel_parameter β e p U hU j T hT hInj
    (fun x hx=>actual_coarea_euclidean_reduced_param_smoothAt W μ hμ hmul a hFirst c p d k x (hUse x hx)) hTIm hMT
  rw [hImage] at hm
  rw [hm,actual_coarea_fixed_clock_reduced_measure_apply W μ hμ hmul a hFirst c d A hA]
  have hMap : Measure.map E (volume.restrict T)=d.addHaar.restrict A₀ := by
    rw [←Measure.restrict_map E.continuous.measurable hA₀,actual_coarea_reduced_frame_map_volume d k]
  change _ = ∫⁻ z,ρ z ∂d.addHaar.restrict A₀
  have hE : MeasurableEmbedding (E : EU→KS) :=
    E.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [←hMap,hE.lintegral_map]
  exact setLIntegral_congr_fun hT fun x hx =>
    actual_coarea_euclidean_reduced_abs_signed W μ hμ hmul a hFirst c p d k hω x (hUse x hx)

include hμ hmul hFirst in
/-- Equality on exactly the common original level open, as
Borel measures of the same literal level. Outside the actual
overlap both measures in the statement are restricted. -/
theorem actual_coarea_split_fibre_beta_measure_on_native_overlap (c : TD) (d : Basis J ℝ KS)
    [MeasurableSpace (W.Level μ c)] [BorelSpace (W.Level μ c)] (hω : ψ.IsSymplectic w)
    (e : EU≃L[ℝ]KS) (p : W.Level μ c) (U : Opens (W.Level μ c))
    (hU : letI := W.levelChart μ c hμ hmul
      (U:Set (W.Level μ c))⊆(chartAt KS p).source) :
    letI := W.levelChart μ c hμ hmul
    letI := W.levelIsManifold μ c hμ hmul
    let F := actualCoareaSplitFibreLift W μ a hFirst c
    Measure.map F ((actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d).restrict (F ⁻¹' U)) =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) e p U).restrict
        (actualCoareaSplitFibreImage W μ a c) := by
  letI := W.levelChart μ c hμ hmul
  letI := W.levelIsManifold μ c hμ hmul
  let F := actualCoareaSplitFibreLift W μ a hFirst c
  let O := actualCoareaSplitFibreOpen a c
  let V := actualCoareaSplitFibreImage W μ a c
  let β := actualOriginalWindowBeta hω μ hμ hmul W c
  let ν := actualCoareaFixedClockReducedMeasure W μ hμ hmul a hFirst c d
  let η := actualBetaNativeWindowMeasure β e p U
  have hF : Measurable F :=
    (actual_coarea_split_fibre_lift_isOpenEmbedding W μ a hFirst c).continuous.measurable
  have hRange : range F=(V:Set (W.Level μ c)) :=
    actual_coarea_split_fibre_lift_range W μ a hFirst c
  change Measure.map F (ν.restrict (F ⁻¹' U))=η.restrict V
  ext B₀ hB₀
  let A : Set O := F ⁻¹' B₀ ∩ F ⁻¹' U
  rw [Measure.map_apply hF hB₀,Measure.restrict_apply (hF hB₀),Measure.restrict_apply hB₀]
  have hA : MeasurableSet A := (hF hB₀).inter (hF U.isOpen.measurableSet)
  have hAU : F '' A⊆U := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  have hEq : F '' A = B₀ ∩ (V:Set (W.Level μ c)) ∩ U := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨hx.1,by rw [←hRange]; exact ⟨x,rfl⟩⟩,hx.2⟩
    · rintro ⟨⟨hy,hv⟩,hu⟩
      have hr : y∈range F := by rwa [hRange]
      obtain ⟨x,rfl⟩ := hr
      exact ⟨x,⟨hy,hu⟩,rfl⟩
  have hMass := actual_coarea_split_fibre_beta_mass_on_Borel_piece W μ hμ hmul a hFirst c d hω
    e p U hU A hA hAU
  change η (F '' A)=ν A at hMass
  have hSupport : η.restrict U=η := actual_beta_native_window_measure_restrict β e p U U Subset.rfl
  have hApp := congrArg (fun k : Measure (W.Level μ c)=>k (B₀ ∩ (V:Set (W.Level μ c)))) hSupport
  rw [Measure.restrict_apply (hB₀.inter V.isOpen.measurableSet)] at hApp
  rw [hEq] at hMass
  exact hMass.symm.trans hApp

#print axioms actualCoareaFixedClockReducedMeasure
#print axioms actual_coarea_fixed_clock_reduced_measure_apply
#print axioms actual_coarea_split_fibre_beta_mass_on_Borel_piece
#print axioms actual_coarea_split_fibre_beta_measure_on_native_overlap
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
