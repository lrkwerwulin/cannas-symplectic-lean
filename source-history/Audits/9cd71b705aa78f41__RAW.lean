import CannasHarness.Chapter17ActualKodairaThurstonExhibitedComplexNoTaming

set_option autoImplicit false
set_option warningAsError true

open Set
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTArbitraryNativeClosedTwoFormActualDeckLift
    (Ω : KTNativeTwoForm) (hc : KTAtlasTwoFormClosed Ω) (w : KTComplex) (g : Coordinates) :
    (ktActualComplexCoverTwoForm Ω (ktComplexDeck g w)).compContinuousLinearMap
      ((ktComplexDeckLinear g).restrictScalars ℝ) = ktActualComplexCoverTwoForm Ω w ∧
    ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ktActualComplexCoverTwoForm Ω) w) = 0 :=
  ⟨ktActualComplexCoverTwoForm_deck Ω g w,ktActualComplexCoverTwoForm_closed Ω hc w⟩

theorem rawKTExactPositiveWedgeOrdinaryTopCoefficient
    (Ω : KTNativeTwoForm) (hs : KTAtlasTwoFormSmooth Ω) (hc : KTAtlasTwoFormClosed Ω)
    (w : KTComplex) :
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (ktKahlerPrimitiveWedge (ktActualComplexCoverTwoForm Ω)) w))
      ![((1:ℂ),0),(Complex.I,0),(0,1),(0,Complex.I)] =
      ktActualComplexCoverTwoForm Ω w ![((0:ℂ),1),((0:ℂ),Complex.I)] :=
  ktKahlerPrimitiveWedge_exterior_top _ (ktActualComplexCoverTwoForm_contDiff Ω hs) w
    (ktActualComplexCoverTwoForm_closed Ω hc w)

theorem rawKTNoOriginalExhibitedComplexJPositiveSmoothClosedTwoForm
    (Ω : KTNativeTwoForm)
    (hs : ∀ x, ContDiffOn ℝ ∞ (ktActualChartTwoFormCoefficients Ω x) (ktComplexChart x).target)
    (hc : ∀ x w, w ∈ (ktComplexChart x).target →
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (ktActualChartTwoFormCoefficients Ω x) w) = 0) :
    ¬ ∀ (q : ActualKTQuotient) (u : TangentSpace KTRealAtlasModel q), u ≠ 0 →
      0 < Ω q ![u,ktActualExhibitedComplexJ q u] := by
  intro ht
  exact ktActualOriginalExhibitedComplex_no_smooth_closed_taming ⟨Ω,hs,hc,ht⟩

#print axioms rawKTArbitraryNativeClosedTwoFormActualDeckLift
#print axioms rawKTExactPositiveWedgeOrdinaryTopCoefficient
#print axioms rawKTNoOriginalExhibitedComplexJPositiveSmoothClosedTwoForm
