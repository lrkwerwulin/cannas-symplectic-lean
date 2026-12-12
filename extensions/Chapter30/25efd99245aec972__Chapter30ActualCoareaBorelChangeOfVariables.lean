import CannasHarness.Chapter30ActualCoareaEuclideanParameters
import CannasHarness.Chapter30ActualLiouvilleBorelChangeOfVariables

/-! Genuine original Liouville measure on every injective Borel
piece of a native phase/slice parameterization. The product uses
dual normalized basis Haar measures in the phase and moment
coordinates. No reduced-volume measure or Fubini identity is
assumed in establishing this original local measure law. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville Ch30ActualTopWedge

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IJ" => 𝓘(ℝ,D×(TD×KS))

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold IB ∞ X] [IsManifold IS ∞ M] in
/-- Every actual phase/slice parameter is in a true open piece on
which the original projection is injective and enters one
original Liouville chart. This does not identify a whole orbit. -/
theorem exists_actual_coarea_injective_parameter_piece (q : D×(TD×KS))
    (hq : q∈actualCoareaProductDomain P a) :
    ∃ U : Opens (D×(TD×KS)), q∈U ∧ (U:Set (D×(TD×KS)))⊆actualCoareaProductDomain P a ∧
      InjOn (actualCoareaProductParam W P a) U ∧
      (U:Set (D×(TD×KS))) ⊆ (actualCoareaProductParam W P a) ⁻¹'
        (chartAt ES (actualCoareaProductParam W P a q)).source := by
  let f := actualCoareaProductParam W P a
  let l : (D×(TD×KS))→G×X := fun v => (P v.1,a.symm v.2)
  obtain ⟨Q,hQ,hEq⟩ := W.ambient_localDiff (l q)
  let O := actualCoareaProductDomain P a
  let g := chartAt ES (f q)
  have hl : ContinuousOn l O :=
    (P.contMDiffOn_toFun.continuousOn.comp continuous_fst.continuousOn (fun _ hv => hv.1)).prodMk
      (a.contMDiffOn_invFun.continuousOn.comp continuous_snd.continuousOn (fun _ hv => hv.2))
  have hf : ContinuousOn f O := W.ambient_localDiff.contMDiff.continuous.comp_continuousOn hl
  have hO := actual_coarea_product_domain_open P a
  let V := O ∩ l ⁻¹' Q.source
  let U : Opens (D×(TD×KS)) :=
    ⟨O ∩ f ⁻¹' g.source ∩ V,
      (hf.isOpen_inter_preimage hO g.open_source).inter (hl.isOpen_inter_preimage hO Q.open_source)⟩
  refine ⟨U,⟨⟨hq,mem_chart_source ES (f q)⟩,hq,hQ⟩,fun _ hv => hv.1.1,?_,fun _ hv=>hv.1.2⟩
  intro v hv z hz eq
  have hL : l v = l z := Q.injOn hv.2.2 hz.2.2
    ((hEq hv.2.2).symm.trans (eq.trans (hEq hz.2.2)))
  exact Prod.ext (P.injOn hv.1.1.1 hz.1.1.1 (congrArg Prod.fst hL))
    (a.symm.injOn hv.1.1.2 hz.1.1.2 (congrArg Prod.snd hL))

variable {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

def actualCoareaPhaseCoordinateDensity (u : D) : ℝ≥0∞ := by
  classical
  exact if h : u∈P.source then
    ENNReal.ofReal |LinearMap.det
      ((actualCoareaChartPhaseJet P u h).trans (actualCoareaLeftPhaseJet hmul (P u)).symm).toLinearEquiv.toLinearMap|
    else 0

def actualCoareaReducedCoordinateDensity (y : TD×KS) : ℝ≥0∞ := by
  classical
  exact if h : y∈a.target then
    ENNReal.ofReal (Real.sqrt (actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d y.1 ⟨y.2,h⟩).det)
    else 0

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]

omit [DecidableEq J] [FiniteDimensional ℝ B] in
theorem actual_coarea_euclidean_frame_map_volume (k : Fin (2*n) ≃ ActualCoareaSlot I J) :
    Measure.map (actualCoareaEuclideanFrame b d k) volume =
      b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar) := by
  let K := actualCoareaEuclideanFrame b d k
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  have hBasis : (actualLiouvilleOrderedBasis n).map K.toLinearEquiv =
      (actualCoareaDomainBasis b d).reindex k.symm := by
    refine DFunLike.ext _ _ fun i => ?_
    rw [Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
    exact actual_coarea_euclidean_frame_apply b d k i
  have hRef : (actualLiouvilleOrderedBasis n).addHaar = (volume : Measure ES) :=
    (EuclideanSpace.basisFun _ ℝ).addHaar_eq_volume
  rw [←hRef,Basis.map_addHaar,hBasis,Basis.addHaar_reindex]
  unfold actualCoareaDomainBasis
  rw [Basis.addHaar_reindex,Basis.prod_addHaar,Basis.prod_addHaar]

variable [MeasurableSpace M]

include hμ hmul hFirst in
theorem actual_original_Liouville_measure_coarea_on_native_Borel_piece
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (k : Fin (2*n) ≃ ActualCoareaSlot I J) (p : M) (U : Set (D×(TD×KS)))
    (hU : MeasurableSet U) (hDom : U⊆actualCoareaProductDomain P a)
    (hInj : InjOn (actualCoareaProductParam W P a) U)
    (hStock : U⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source) :
    η.measure (actualCoareaProductParam W P a '' U) =
      ∫⁻ v in U, actualCoareaPhaseCoordinateDensity P hmul v.1 *
        actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2
        ∂(b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar)) := by
  let K := actualCoareaEuclideanFrame b d k
  let f := actualCoareaProductParam W P a
  let F := actualCoareaFlatParam W P a b d k
  let T := K ⁻¹' U
  let E := b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar)
  let ρ (v : D×(TD×KS)) := actualCoareaPhaseCoordinateDensity P hmul v.1 *
    actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2
  have hT : MeasurableSet T := K.continuous.measurable hU
  have hIm : F '' T = f '' U := by
    rw [show F=f∘K from rfl, Set.image_comp]
    exact congrArg (Set.image f) (K.surjective.image_preimage U)
  have hSmooth (x : ES) (hx : x∈T) : ContMDiffAt IS IS ∞ F x :=
    actual_coarea_flat_param_smoothAt W P a b d k x (hDom hx)
  have hInj' : InjOn F T := fun _ hx _ hy h => K.injective (hInj hx hy h)
  have hSub : T⊆F ⁻¹' (chartAt ES p).source := fun _ hx=>hStock hx
  have hMass := actual_liouville_image_change_variables_via_signed_form w η p F T hT hSmooth hInj' hSub
  rw [hIm] at hMass
  have hMap : Measure.map K (volume.restrict T) = E.restrict U := by
    rw [←Measure.restrict_map K.continuous.measurable hU,actual_coarea_euclidean_frame_map_volume b d k]
  change η.measure (f '' U) = ∫⁻ v, ρ v ∂E.restrict U
  have hemb : MeasurableEmbedding (K : ES→D×(TD×KS)) :=
    K.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [hMass,←hMap,hemb.lintegral_map]
  apply setLIntegral_congr_fun hT
  intro x hx
  have h := actual_coarea_flat_param_signed_density W P a μ hμ hmul hFirst b d hω k x (hDom hx)
  change ENNReal.ofReal |actualSignedLiouvilleInCoordinates w F x| = ρ (K x)
  rw [h,ENNReal.ofReal_mul (abs_nonneg _)]
  unfold ρ actualCoareaPhaseCoordinateDensity actualCoareaReducedCoordinateDensity
  rw [dif_pos (hDom hx).1,dif_pos (hDom hx).2]

include hμ hmul hFirst in
/-- The local moment pushforward on every Borel set of actual values.
The preimage condition is literally on the dual-clock coordinate,
not an auxiliary parameter changing the target Haar convention. -/
theorem actual_original_moment_pushforward_coarea_on_native_piece [BorelSpace M]
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (k : Fin (2*n) ≃ ActualCoareaSlot I J) (p : M) (U : Set (D×(TD×KS)))
    (hU : MeasurableSet U) (hDom : U⊆actualCoareaProductDomain P a)
    (hInj : InjOn (actualCoareaProductParam W P a) U)
    (hStock : U⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source)
    (V : Set TD) (hV : MeasurableSet V) :
    Measure.map μ (η.measure.restrict (actualCoareaProductParam W P a '' U)) V =
      ∫⁻ v in U ∩ (fun q : D×(TD×KS)=>q.2.1) ⁻¹' V,
        actualCoareaPhaseCoordinateDensity P hmul v.1 *
          actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2
        ∂(b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar)) := by
  let F := actualCoareaProductParam W P a
  let q : (D×(TD×KS))→TD := fun v => v.2.1
  let E := U ∩ q ⁻¹' V
  have hm : Measurable μ := hμ.smooth.continuous.measurable
  have hq : Measurable q := measurable_fst.comp measurable_snd
  have hE : MeasurableSet E := hU.inter (hq hV)
  have hEU : E⊆U := inter_subset_left
  have hEq : μ ⁻¹' V ∩ F '' U = F '' E := by
    ext y
    constructor
    · rintro ⟨hy,v,hv,rfl⟩
      have hs : μ (F v)=q v :=
        actual_coarea_product_param_moment W P a μ hμ hFirst v (hDom hv)
      exact ⟨v,⟨hv,(congrArg (fun c : TD=>c∈V) hs).mp hy⟩,rfl⟩
    · rintro ⟨v,⟨hv,hqv⟩,rfl⟩
      have hs : μ (F v)=q v :=
        actual_coarea_product_param_moment W P a μ hμ hFirst v (hDom hv)
      exact ⟨(congrArg (fun c : TD=>c∈V) hs).mpr hqv,⟨v,hv,rfl⟩⟩
  change Measure.map μ (η.measure.restrict (F '' U)) V = _
  rw [Measure.map_apply hm hV,Measure.restrict_apply (hm hV),hEq]
  exact actual_original_Liouville_measure_coarea_on_native_Borel_piece W P a μ hμ hmul hFirst b d
    η hω k p E hE (hEU.trans hDom) (hInj.mono hEU) (hEU.trans hStock)

#print axioms exists_actual_coarea_injective_parameter_piece
#print axioms actual_coarea_euclidean_frame_map_volume
#print axioms actual_original_Liouville_measure_coarea_on_native_Borel_piece
#print axioms actual_original_moment_pushforward_coarea_on_native_piece
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
