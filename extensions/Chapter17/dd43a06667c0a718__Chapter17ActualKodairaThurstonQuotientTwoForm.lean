import CannasHarness.Chapter17ActualKodairaThurstonCanonicalTwoFormChartModel
import CannasHarness.Chapter17ActualKodairaThurstonRealAtlasProjection
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! The actual real alternating two-form on the true original quotient.
Its preferred-chart coefficient is proven compatible with arbitrary
actual original overlapping charts, not simply posited at each point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

/-- The actual derivative of each original overlap preserves the
computed genuine constant tensor. -/
theorem ktActualCanonicalTwoForm_transition_covariance (x y : Phase)
    (w : KTComplex) (hw : w ∈ (ktComplexTransition x y).source) :
    ktCanonicalTwoFormInChart.compContinuousLinearMap (fderiv ℝ (ktComplexTransition x y) w) =
      ktCanonicalTwoFormInChart := by
  obtain ⟨γ,hγ⟩ := ktComplexTransition_hasFDerivAt x y w hw
  rw [(hγ.restrictScalars ℝ).fderiv]
  exact ktCanonicalTwoForm_complex_deck_linear (printedGammaCoordinates.symm γ)

abbrev KTNativeTwoForm :=
  (q : ActualKTQuotient) → (TangentSpace KTRealAtlasModel q) [⋀^Fin 2]→L[ℝ] ℝ

/-- The genuine quotient covector is given in the existing preferred
chart. Below all other chart coefficients are computed by actual pullback. -/
def ktActualQuotientCanonicalTwoForm : KTNativeTwoForm :=
  fun _ => ktCanonicalTwoFormInChart

def ktActualChartTwoFormCoefficients (β : KTNativeTwoForm) (x : Phase) (w : KTComplex) :
    KTComplex [⋀^Fin 2]→L[ℝ] ℝ :=
  (β ((ktComplexChart x).symm w)).compContinuousLinearMap
    (fderiv ℝ (chartAt KTComplex ((ktComplexChart x).symm w) ∘ (ktComplexChart x).symm) w)

theorem ktActualQuotientCanonicalTwoForm_chart_coefficients (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartTwoFormCoefficients ktActualQuotientCanonicalTwoForm x w =
      ktCanonicalTwoFormInChart := by
  let q := (ktComplexChart x).symm w
  let C := chartAt KTComplex q
  have hc : C ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
  obtain ⟨y,hy⟩ := hc
  have hq : q ∈ (ktComplexChart y).source := by
    rw [hy]
    exact mem_chart_source KTComplex q
  have hxy : w ∈ (ktComplexTransition x y).source := by
    rw [ktComplexTransition,OpenPartialHomeomorph.trans_source]
    exact ⟨hw,hq⟩
  change ktCanonicalTwoFormInChart.compContinuousLinearMap
    (fderiv ℝ (C ∘ (ktComplexChart x).symm) w) = ktCanonicalTwoFormInChart
  rw [← hy]
  exact ktActualCanonicalTwoForm_transition_covariance x y w hxy

def KTAtlasTwoFormSmooth (β : KTNativeTwoForm) : Prop :=
  ∀ x, ContDiffOn ℝ ∞ (ktActualChartTwoFormCoefficients β x) (ktComplexChart x).target

/-- Ordinary exterior derivative on a chart: alternating uncurrying of
the real Fréchet derivative, with the usual signed omission convention.
The result is an actual continuous alternating three-covector. -/
def ktActualChartTwoFormExteriorDerivative (β : KTNativeTwoForm) (x : Phase) (w : KTComplex) :
    KTComplex [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (ktActualChartTwoFormCoefficients β x) w)

def KTAtlasTwoFormClosed (β : KTNativeTwoForm) : Prop :=
  ∀ x w, w ∈ (ktComplexChart x).target → ktActualChartTwoFormExteriorDerivative β x w = 0

def KTTwoFormNondegenerate (β : KTNativeTwoForm) : Prop :=
  ∀ (q : ActualKTQuotient) (u : TangentSpace KTRealAtlasModel q),
    (∀ v : TangentSpace KTRealAtlasModel q, β q ![u,v] = 0) → u = 0

theorem ktActualQuotientCanonicalTwoForm_smooth :
    KTAtlasTwoFormSmooth ktActualQuotientCanonicalTwoForm := by
  intro x
  have hc : ContDiffOn ℝ ∞ (fun _ : KTComplex => ktCanonicalTwoFormInChart) (ktComplexChart x).target :=
    contDiffOn_const
  exact hc.congr fun _ h => ktActualQuotientCanonicalTwoForm_chart_coefficients x h

theorem ktActualQuotientCanonicalTwoForm_closed :
    KTAtlasTwoFormClosed ktActualQuotientCanonicalTwoForm := by
  intro x w hw
  have hn : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target :=
    (ktComplexChart x).open_target.mem_nhds hw
  have he : ktActualChartTwoFormCoefficients ktActualQuotientCanonicalTwoForm x =ᶠ[𝓝 w]
      (fun _ : KTComplex => ktCanonicalTwoFormInChart) :=
    hn.mono fun _ ht => ktActualQuotientCanonicalTwoForm_chart_coefficients x ht
  have hd : fderiv ℝ (ktActualChartTwoFormCoefficients ktActualQuotientCanonicalTwoForm x) w =
      fderiv ℝ (fun _ : KTComplex => ktCanonicalTwoFormInChart) w := he.fderiv_eq
  unfold ktActualChartTwoFormExteriorDerivative
  rw [hd,fderiv_const_apply]
  exact map_zero _

theorem ktActualQuotientCanonicalTwoForm_nondegenerate :
    KTTwoFormNondegenerate ktActualQuotientCanonicalTwoForm := by
  intro q u hu
  exact ktCanonicalTwoFormInChart_nondegenerate u hu

#print axioms ktActualCanonicalTwoForm_transition_covariance
#print axioms ktActualQuotientCanonicalTwoForm_chart_coefficients
#print axioms ktActualQuotientCanonicalTwoForm_smooth
#print axioms ktActualQuotientCanonicalTwoForm_closed
#print axioms ktActualQuotientCanonicalTwoForm_nondegenerate

end CannasHarness.Ch17ActualKodairaThurston
