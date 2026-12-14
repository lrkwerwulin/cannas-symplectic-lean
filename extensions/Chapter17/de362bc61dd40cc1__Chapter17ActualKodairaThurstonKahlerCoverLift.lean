import CannasHarness.Chapter17ActualKodairaThurstonExactPositiveComplexGeometry
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The literal complex cover pulls every native smooth closed form back
to a smooth closed deck-covariant alternating field. For an original
form taming the exhibited J, its value on the actual complex η-axis
is strictly positive. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

def ktActualProjectionComplexCover (w : KTComplex) : ActualKTQuotient :=
  ktProjection (ktRealCoordinates w)

theorem ktActualProjectionComplexCover_deck (g : Coordinates) (w : KTComplex) :
    ktActualProjectionComplexCover (ktComplexDeck g w) = ktActualProjectionComplexCover w := by
  have hCoord : ktRealCoordinates (ktComplexDeck g w) = affineDeck g (ktRealCoordinates w) := by
    apply ktComplexCoordinates_leftInverse.injective
    rw [ktComplexCoordinates_rightInverse,ktComplexCoordinates_affineDeck,ktComplexCoordinates_rightInverse]
  unfold ktActualProjectionComplexCover
  rw [hCoord]
  let γ := printedGammaCoordinates g
  have h := ktProjection_smul γ (ktRealCoordinates w)
  rwa [actual_gamma_smul_readout,show printedGammaCoordinates.symm γ = g from
    printedGammaCoordinates.symm_apply_apply g] at h

def ktActualPreferredProjectionDerivative (w : KTComplex) : KTComplex →L[ℝ] KTComplex :=
  fderiv ℝ (chartAt KTComplex (ktActualProjectionComplexCover w) ∘ ktActualProjectionComplexCover) w

theorem ktActualComplexCover_center_window (w : KTComplex) :
    w ∈ (ktComplexChart (ktRealCoordinates w)).target :=
  ktLocalCube_self (ktRealCoordinates w)

theorem ktActualPreferredProjectionDerivative_hasActualLabel (w : KTComplex) :
    ∃ g : Coordinates, HasFDerivAt
      (chartAt KTComplex (ktActualProjectionComplexCover w) ∘ ktActualProjectionComplexCover)
      ((ktComplexDeckLinear g).restrictScalars ℝ) w := by
  let C := chartAt KTComplex (ktActualProjectionComplexCover w)
  obtain ⟨y,hy⟩ := chart_mem_atlas KTComplex (ktActualProjectionComplexCover w)
  have hsource : ktActualProjectionComplexCover w ∈ (ktComplexChart y).source := by
    rw [hy]
    exact mem_chart_source KTComplex _
  have hw : w ∈ (ktComplexTransition (ktRealCoordinates w) y).source := by
    rw [ktComplexTransition,OpenPartialHomeomorph.trans_source]
    exact ⟨ktActualComplexCover_center_window w,hsource⟩
  obtain ⟨γ,hγ⟩ := ktComplexTransition_hasFDerivAt (ktRealCoordinates w) y w hw
  refine ⟨printedGammaCoordinates.symm γ,?_⟩
  change HasFDerivAt (C ∘ ktActualProjectionComplexCover) _ w
  rw [← show ktComplexChart y = C from hy]
  exact hγ.restrictScalars ℝ

theorem ktActualPreferredProjectionDerivative_deck_chain (g : Coordinates) (w : KTComplex) :
    (ktActualPreferredProjectionDerivative (ktComplexDeck g w)).comp
      ((ktComplexDeckLinear g).restrictScalars ℝ) = ktActualPreferredProjectionDerivative w := by
  let C := chartAt KTComplex (ktActualProjectionComplexCover w)
  let f : KTComplex → KTComplex := C ∘ ktActualProjectionComplexCover
  let D := ktComplexDeckLinear g
  obtain ⟨h,hh⟩ := ktActualPreferredProjectionDerivative_hasActualLabel (ktComplexDeck g w)
  rw [ktActualProjectionComplexCover_deck g w] at hh
  change HasFDerivAt f _ (ktComplexDeck g w) at hh
  have hd := hh.comp w ((ktComplexDeck_hasFDerivAt g w).restrictScalars ℝ)
  have he : f ∘ ktComplexDeck g = f := by
    funext x
    simp only [f,Function.comp_apply,ktActualProjectionComplexCover_deck]
  rw [he] at hd
  unfold ktActualPreferredProjectionDerivative
  rw [ktActualProjectionComplexCover_deck g w]
  change (fderiv ℝ f (ktComplexDeck g w)).comp (D.restrictScalars ℝ) = fderiv ℝ f w
  rw [hh.fderiv,hd.fderiv]

def ktActualComplexCoverTwoForm (Ω : KTNativeTwoForm) (w : KTComplex) :
    KTComplex [⋀^Fin 2]→L[ℝ] ℝ :=
  (Ω (ktActualProjectionComplexCover w)).compContinuousLinearMap
    (ktActualPreferredProjectionDerivative w)

theorem ktActualComplexCoverTwoForm_chart (Ω : KTNativeTwoForm) (x : Phase) (w : KTComplex) :
    ktActualComplexCoverTwoForm Ω w = ktActualChartTwoFormCoefficients Ω x w := rfl

theorem ktActualComplexCoverTwoForm_contDiff (Ω : KTNativeTwoForm) (hs : KTAtlasTwoFormSmooth Ω) :
    ContDiff ℝ ∞ (ktActualComplexCoverTwoForm Ω) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  let x := ktRealCoordinates w
  have hFun : ktActualComplexCoverTwoForm Ω = ktActualChartTwoFormCoefficients Ω x :=
    funext (ktActualComplexCoverTwoForm_chart Ω x)
  rw [hFun]
  exact (hs x).contDiffAt ((ktComplexChart x).open_target.mem_nhds (ktActualComplexCover_center_window w))

theorem ktActualComplexCoverTwoForm_closed (Ω : KTNativeTwoForm) (hc : KTAtlasTwoFormClosed Ω)
    (w : KTComplex) :
    ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ktActualComplexCoverTwoForm Ω) w) = 0 := by
  let x := ktRealCoordinates w
  have hFun : ktActualComplexCoverTwoForm Ω = ktActualChartTwoFormCoefficients Ω x :=
    funext (ktActualComplexCoverTwoForm_chart Ω x)
  rw [hFun]
  exact hc x w (ktActualComplexCover_center_window w)

theorem ktActualComplexCoverTwoForm_deck (Ω : KTNativeTwoForm) (g : Coordinates) (w : KTComplex) :
    (ktActualComplexCoverTwoForm Ω (ktComplexDeck g w)).compContinuousLinearMap
      ((ktComplexDeckLinear g).restrictScalars ℝ) = ktActualComplexCoverTwoForm Ω w := by
  unfold ktActualComplexCoverTwoForm
  rw [ktActualProjectionComplexCover_deck g w]
  change (Ω (ktActualProjectionComplexCover w)).compContinuousLinearMap
      ((ktActualPreferredProjectionDerivative (ktComplexDeck g w)).comp
        ((ktComplexDeckLinear g).restrictScalars ℝ)) =
    (Ω (ktActualProjectionComplexCover w)).compContinuousLinearMap
      (ktActualPreferredProjectionDerivative w)
  rw [ktActualPreferredProjectionDerivative_deck_chain]

def KTNativeTamesExhibitedComplex (Ω : KTNativeTwoForm) : Prop :=
  ∀ (q : ActualKTQuotient) (u : TangentSpace KTRealAtlasModel q), u ≠ 0 →
    0 < Ω q ![u,ktActualExhibitedComplexJ q u]

/-- The derivative of the actual covering preserves both η-axis basis
vectors, not just their positive oriented span. -/
theorem ktActualPreferredProjectionDerivative_eta (w : KTComplex) (z : ℂ) :
    ktActualPreferredProjectionDerivative w ((0:ℂ),z) = ((0:ℂ),z) := by
  obtain ⟨g,hg⟩ := ktActualPreferredProjectionDerivative_hasActualLabel w
  unfold ktActualPreferredProjectionDerivative
  rw [hg.fderiv]
  change ktComplexDeckLinear g ((0:ℂ),z) = _
  rw [ktComplexDeckLinear_apply]
  simp

theorem ktActualComplexCoverTwoForm_taming_eta_positive
    (Ω : KTNativeTwoForm) (ht : KTNativeTamesExhibitedComplex Ω) (w : KTComplex) :
    0 < ktActualComplexCoverTwoForm Ω w ![((0:ℂ),1),((0:ℂ),Complex.I)] := by
  let q := ktActualProjectionComplexCover w
  let u : TangentSpace KTRealAtlasModel q := ((0:ℂ),1)
  have hu : u ≠ 0 := by
    intro hu
    have hh := congrArg (fun v : KTComplex => v.2) hu
    exact one_ne_zero hh
  have hj : ktActualExhibitedComplexJ q u = ((0:ℂ),Complex.I) := by
    rw [ktActualExhibitedComplexJ_eval]
    simp [ktOriginalChartComplexTurn,u]
  have hpos := ht q u hu
  rw [hj] at hpos
  unfold ktActualComplexCoverTwoForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hArg :
      (fun i : Fin 2 => ktActualPreferredProjectionDerivative w
        (![((0:ℂ),1),((0:ℂ),Complex.I)] i)) = ![((0:ℂ),1),((0:ℂ),Complex.I)] := by
    funext i
    fin_cases i
    · exact ktActualPreferredProjectionDerivative_eta w 1
    · exact ktActualPreferredProjectionDerivative_eta w Complex.I
  change 0 < Ω q (fun i : Fin 2 => ktActualPreferredProjectionDerivative w
    (![((0:ℂ),1),((0:ℂ),Complex.I)] i))
  rw [hArg]
  exact hpos

#print axioms ktActualProjectionComplexCover_deck
#print axioms ktActualPreferredProjectionDerivative_hasActualLabel
#print axioms ktActualPreferredProjectionDerivative_deck_chain
#print axioms ktActualComplexCoverTwoForm_chart
#print axioms ktActualComplexCoverTwoForm_contDiff
#print axioms ktActualComplexCoverTwoForm_closed
#print axioms ktActualComplexCoverTwoForm_deck
#print axioms ktActualComplexCoverTwoForm_taming_eta_positive

end CannasHarness.Ch17ActualKodairaThurston
