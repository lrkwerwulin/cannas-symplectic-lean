import CannasHarness.Chapter30ActualReducedBetaBorelJacobian
import CannasHarness.Chapter30ActualShrunkenBetaFullChartCoordinates

/-! The native measure on one genuine chart-open is the actual
beta top-density pushforward, extended by zero off that open.
Restrictions, re-centered ordered frames, and signed symplectic
diffeomorphisms use the verified Jacobian change of variables. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function TopologicalSpace Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
open Ch30ActualReducedBeta Ch30ActualInvariantBeta

variable {E F L M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [MeasurableSpace L] [BorelSpace L] [MeasurableSpace M] [BorelSpace M] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def actualBetaNativeWindowMeasure (β : SymplecticForm E L) (a : EU≃L[ℝ]E) (p : L)
    (V : Opens L) : Measure L :=
  let A := actualShrunkenChartCoordinates a p V
  Measure.map (fun x : A=>actualBetaChartParam a p x.val) (actualBetaWeightedPiece β a p A)

theorem actual_beta_native_window_measure_apply (β : SymplecticForm E L) (a : EU≃L[ℝ]E) (p : L)
    (V : Opens L) (B : Set L) (hB : MeasurableSet B) :
    actualBetaNativeWindowMeasure β a p V B=
      actualBetaWeightedCoordinates β a p
        (actualShrunkenChartCoordinates a p V ∩ (actualBetaChartParam a p)⁻¹' B) := by
  let A := actualShrunkenChartCoordinates a p V
  let f : A→L := fun x=>actualBetaChartParam a p x.val
  have hC : Continuous f := continuousOn_iff_continuous_restrict.mp
    ((actual_beta_chart_param_continuousOn a p).mono inter_subset_left)
  have hA := (actual_shrunken_chart_coordinates_open a p V).measurableSet
  change Measure.map f (Measure.comap (Subtype.val : A→EU) (actualBetaWeightedCoordinates β a p)) B=_
  rw [Measure.map_apply hC.measurable hB,(MeasurableEmbedding.subtype_coe hA).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  · rintro ⟨hx,hx'⟩
    exact ⟨⟨x,hx⟩,hx',rfl⟩

theorem actual_beta_native_window_measure_restrict (β : SymplecticForm E L) (a : EU≃L[ℝ]E) (p : L)
    (U V : Opens L) (hUV : (U:Set L)⊆V) :
    (actualBetaNativeWindowMeasure β a p V).restrict U=actualBetaNativeWindowMeasure β a p U := by
  ext B hB
  rw [Measure.restrict_apply hB,actual_beta_native_window_measure_apply _ _ _ _ _
    (hB.inter U.isOpen.measurableSet),actual_beta_native_window_measure_apply _ _ _ _ _ hB]
  congr 1
  ext y
  change (y∈actualBetaChartDomain a p ∧ actualBetaChartParam a p y∈V) ∧
    (actualBetaChartParam a p y∈B ∧ actualBetaChartParam a p y∈U) ↔
    (y∈actualBetaChartDomain a p ∧ actualBetaChartParam a p y∈U) ∧ actualBetaChartParam a p y∈B
  exact ⟨fun h=>⟨⟨h.1.1,h.2.2⟩,h.2.1⟩,fun h=>⟨⟨h.1.1,hUV h.1.2⟩,h.2,h.1.2⟩⟩

theorem actual_beta_native_window_measure_transport
    (α : SymplecticForm E L) (β : SymplecticForm F M)
    (a : EU≃L[ℝ]E) (b : EU≃L[ℝ]F) (p : L) (q : M)
    (f : L→M) (hf : ContMDiff IE IF ∞ f) (hi : Injective f)
    (hω : Form.pullback f β.form=α.form)
    (U : Opens L) (V : Opens M) (hU : (U:Set L)⊆(chartAt E p).source)
    (hV : (V:Set M)⊆(chartAt F q).source) (he : (V:Set M)=f '' (U:Set L)) :
    Measure.map f (actualBetaNativeWindowMeasure α a p U)=actualBetaNativeWindowMeasure β b q V := by
  ext B hB
  let A := actualShrunkenChartCoordinates a p U
  let C := actualShrunkenChartCoordinates b q V
  let t := actualBetaTransition a b p q f
  let J := A ∩ (actualBetaChartParam a p)⁻¹'(f ⁻¹' B)
  obtain ⟨hA,hC⟩ := actual_beta_transition_complete_shrunken_coordinates a b p q f U V hU hV he
  change t '' A=C at hC
  have hJ : MeasurableSet J := by
    have hCont : ContinuousOn (f∘actualBetaChartParam a p) (actualBetaChartDomain a p) :=
      hf.continuous.comp_continuousOn (actual_beta_chart_param_continuousOn a p)
    have hcont := continuousOn_iff_continuous_restrict.mp (hCont.mono (show A⊆_ from inter_subset_left))
    have hemb := MeasurableEmbedding.subtype_coe (actual_shrunken_chart_coordinates_open a p U).measurableSet
    convert hemb.measurableSet_image.mpr (hcont.measurable hB) using 1
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨⟨z,hz⟩,hz',rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  have hI : t '' J=C ∩ (actualBetaChartParam b q)⁻¹' B := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,?_⟩
      · rw [←hC]
        exact ⟨z,hz.1,rfl⟩
      · change actualBetaChartParam b q (t z)∈B
        rw [(actual_beta_transition_maps_to_chart a b p q f z (hA hz.1)).2]
        exact hz.2
    · rintro ⟨hy,hyB⟩
      have hy' : y∈t '' A := by rw [hC]; exact hy
      obtain ⟨z,hz,rfl⟩ := hy'
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      change actualBetaChartParam b q (t z)∈B at hyB
      rw [(actual_beta_transition_maps_to_chart a b p q f z (hA hz)).2] at hyB
      exact hyB
  rw [Measure.map_apply hf.continuous.measurable hB,
    actual_beta_native_window_measure_apply _ _ _ _ _ (hf.continuous.measurable hB),
    actual_beta_native_window_measure_apply _ _ _ _ _ hB]
  change actualBetaWeightedCoordinates α a p J=actualBetaWeightedCoordinates β b q (C ∩ (actualBetaChartParam b q)⁻¹' B)
  rw [←hI]
  exact (actual_beta_Borel_piece_weighted_mass α β a b p q f hf hi hω J hJ
    ((inter_subset_left : J⊆A).trans hA)).2.symm

theorem actual_beta_native_window_measure_change_chart
    (β : SymplecticForm E L) (a b : EU≃L[ℝ]E) (p q : L) (U : Opens L)
    (hp : (U:Set L)⊆(chartAt E p).source) (hq : (U:Set L)⊆(chartAt E q).source) :
    actualBetaNativeWindowMeasure β a p U=actualBetaNativeWindowMeasure β b q U := by
  have h : Form.pullback (id : L→L) β.form=β.form := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    change β.form y ((mfderiv IE IE (id : L→L) y) ∘ v)=β.form y v
    rw [mfderiv_id]
    rfl
  simpa only [Measure.map_id] using actual_beta_native_window_measure_transport
    β β a b p q id contMDiff_id injective_id h U U hp hq ((image_id (U:Set L)).symm)

#print axioms actualBetaNativeWindowMeasure
#print axioms actual_beta_native_window_measure_apply
#print axioms actual_beta_native_window_measure_restrict
#print axioms actual_beta_native_window_measure_transport
#print axioms actual_beta_native_window_measure_change_chart

end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
