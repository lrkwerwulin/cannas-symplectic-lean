import CannasHarness.Chapter30ActualCoareaBorelChangeOfVariables

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2850000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoareaRaw
open Ch30ActualPhaseCoarea Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville Ch30ActualTopWedge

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
local notation "IQ" => 𝓘(ℝ,TD×KS)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))

include hμ hmul in
theorem actual_phase_regular_input_has_real_original_coordinates [IsManifold ID ∞ G]
    (g : G) (x : X) :
    ∃ (P : PartialDiffeomorph ID ID D G ∞)
      (a : PartialDiffeomorph IB IQ X (TD×KS) ∞) (q : D×(TD×KS)),
      (∀ y∈a.source,(a y).1=μ (W.slice y)) ∧
      ∃ U : Opens (D×(TD×KS)), q∈U ∧ (U:Set (D×(TD×KS)))⊆P.source×ˢa.target ∧
        actualCoareaProductParam W P a q=W.ambient (g,x) ∧
        InjOn (actualCoareaProductParam W P a) U ∧
        ∀ v∈U,μ (actualCoareaProductParam W P a v)=v.2.1 := by
  obtain ⟨a,ha,hc⟩ := exists_actual_coarea_slice_split_chart W μ hμ hmul x
  let P := (actualCoverTargetChart (E:=D) g).symm
  let q := ((chartAt D g) g,a x)
  have hg : g∈(chartAt D g).source := mem_chart_source D g
  have hq : q∈actualCoareaProductDomain P a := ⟨(chartAt D g).map_source hg,a.map_source ha⟩
  obtain ⟨U,hU,hDom,hInj,_⟩ := exists_actual_coarea_injective_parameter_piece W P a q hq
  refine ⟨P,a,q,hc,U,hU,hDom,?_,hInj,fun v hv => actual_coarea_product_param_moment W P a μ hμ hc v (hDom hv)⟩
  exact congrArg W.ambient (Prod.ext ((chartAt D g).left_inv hg) (a.left_inv ha))

variable
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=μ (W.slice x))
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

include hμ hmul hFirst in
theorem actual_original_fibre_slice_density_at_a_true_parameter
    (hω : ψ.IsSymplectic w) (v : D×(TD×KS)) (hv : v∈P.source×ˢa.target) :
    ∃ k : Fin (2*n) ≃ ActualCoareaSlot I J,
      ∀ (x : ES) (h : actualCoareaEuclideanFrame b d k x∈P.source×ˢa.target),
        let y := actualCoareaEuclideanFrame b d k x
        |actualSignedLiouvilleInCoordinates w (actualCoareaFlatParam W P a b d k) x| =
          |LinearMap.det ((actualCoareaChartPhaseJet P y.1 h.1).trans
              (actualCoareaLeftPhaseJet hmul (P y.1)).symm).toLinearEquiv.toLinearMap| *
          Real.sqrt (actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d y.2.1 ⟨y.2.2,h.2⟩).det := by
  obtain ⟨k⟩ := exists_actual_coarea_euclidean_frame_order W P a b d v hv
  exact ⟨k,fun x h=>actual_coarea_flat_param_signed_density W P a μ hμ hmul hFirst b d hω k x h⟩

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]
  [MeasurableSpace M] [BorelSpace M]

include hμ hmul hFirst in
theorem actual_original_Liouville_measurable_piece_no_density_assumption
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (q : D×(TD×KS)) (hq : q∈P.source×ˢa.target) :
    ∃ V : Opens (D×(TD×KS)), q∈V ∧ ∀ U : Set (D×(TD×KS)),
      MeasurableSet U → U⊆V →
        (η.measure ((fun v : D×(TD×KS)=>W.ambient (P v.1,a.symm v.2)) '' U) =
          ∫⁻ v in U,actualCoareaPhaseCoordinateDensity P hmul v.1 *
            actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2
            ∂(b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar))) ∧
        ∀ Dv : Set TD, MeasurableSet Dv →
          Measure.map μ (η.measure.restrict ((fun v : D×(TD×KS)=>W.ambient (P v.1,a.symm v.2)) '' U)) Dv =
            ∫⁻ v in U ∩ (fun q' : D×(TD×KS)=>q'.2.1) ⁻¹' Dv,
              actualCoareaPhaseCoordinateDensity P hmul v.1 *
                actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2
                ∂(b.addHaar.prod ((actualCoareaContinuousDualBasis b).addHaar.prod d.addHaar)) := by
  obtain ⟨V,hV,hDom,hInj,hStock⟩ := exists_actual_coarea_injective_parameter_piece W P a q hq
  obtain ⟨k⟩ := exists_actual_coarea_euclidean_frame_order W P a b d q hq
  refine ⟨V,hV,fun U hU hUV => ⟨?_, ?_⟩⟩
  · exact actual_original_Liouville_measure_coarea_on_native_Borel_piece W P a μ hμ hmul hFirst b d
      η hω k _ U hU (hUV.trans hDom) (hInj.mono hUV) (hUV.trans hStock)
  · intro Dv hDv
    exact actual_original_moment_pushforward_coarea_on_native_piece W P a μ hμ hmul hFirst b d
      η hω k _ U hU (hUV.trans hDom) (hInj.mono hUV) (hUV.trans hStock) Dv hDv

#print axioms actual_phase_regular_input_has_real_original_coordinates
#print axioms actual_original_fibre_slice_density_at_a_true_parameter
#print axioms actual_original_Liouville_measurable_piece_no_density_assumption
end CannasHarness.Smooth.Ch30ActualPhaseCoareaRaw
