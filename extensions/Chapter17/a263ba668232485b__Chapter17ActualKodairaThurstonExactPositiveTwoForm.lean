import CannasHarness.Chapter17ActualKodairaThurstonExactPositivePrimitive
import CannasHarness.Chapter17ActualKodairaThurstonQuotientTwoForm
import Mathlib.Tactic.NormNum

/-! The actual nonzero positive-base tensor, as the signed alternating
Fréchet exterior derivative of the genuine global one-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

def ktPositiveAltOneCLM : (KTComplex →L[ℝ] ℝ) →L[ℝ] (KTComplex [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := KTComplex) (F := ℝ)
    (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

theorem ktPositiveAltOneCLM_eval (f : KTComplex →L[ℝ] ℝ) (a : Fin 1 → KTComplex) :
    ktPositiveAltOneCLM f a = f (a 0) := rfl

def ktExactPositiveChartTwoForm : KTComplex [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (ktPositiveAltOneCLM.comp ktPositivePrimitiveDerivative)

def ktExactPositiveChartPair (u v : KTComplex) : ℝ :=
  u.1.re * v.1.im - u.1.im * v.1.re

theorem ktExactPositiveChartTwoForm_eval (a : Fin 2 → KTComplex) :
    ktExactPositiveChartTwoForm a = ktExactPositiveChartPair (a 0) (a 1) := by
  unfold ktExactPositiveChartTwoForm
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : (Fin.removeNth (0 : Fin 2) a) (0 : Fin 1) = a 1 := rfl
  have h1 : (Fin.removeNth (1 : Fin 2) a) (0 : Fin 1) = a 0 := rfl
  simp only [ContinuousLinearMap.comp_apply,ktPositiveAltOneCLM_eval,
    ktPositivePrimitiveDerivative_eval,h0,h1,ktExactPositiveChartPair]
  norm_num
  ring

theorem ktExactPositiveChartTwoForm_deck_linear (g : Coordinates) :
    ktExactPositiveChartTwoForm.compContinuousLinearMap ((ktComplexDeckLinear g).restrictScalars ℝ) =
      ktExactPositiveChartTwoForm := by
  apply ContinuousAlternatingMap.ext
  intro a
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ktExactPositiveChartTwoForm_eval,ktExactPositiveChartTwoForm_eval]
  change ktExactPositiveChartPair (ktComplexDeckLinear g (a 0)) (ktComplexDeckLinear g (a 1)) = _
  rw [ktComplexDeckLinear_apply,ktComplexDeckLinear_apply]
  rfl

theorem ktExactPositiveChartTwoForm_transition (x y : Phase)
    (w : KTComplex) (hw : w ∈ (ktComplexTransition x y).source) :
    ktExactPositiveChartTwoForm.compContinuousLinearMap (fderiv ℝ (ktComplexTransition x y) w) =
      ktExactPositiveChartTwoForm := by
  obtain ⟨γ,hγ⟩ := ktComplexTransition_hasFDerivAt x y w hw
  rw [(hγ.restrictScalars ℝ).fderiv]
  exact ktExactPositiveChartTwoForm_deck_linear (printedGammaCoordinates.symm γ)

def ktActualExactPositiveTwoForm : KTNativeTwoForm := fun _ => ktExactPositiveChartTwoForm

theorem ktActualExactPositiveTwoForm_chart_coefficient (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x w =
      ktExactPositiveChartTwoForm := by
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
  change ktExactPositiveChartTwoForm.compContinuousLinearMap
    (fderiv ℝ (C ∘ (ktComplexChart x).symm) w) = ktExactPositiveChartTwoForm
  rw [← hy]
  exact ktExactPositiveChartTwoForm_transition x y w hxy

def ktActualPositiveThetaChartAltCoefficients (x : Phase) (w : KTComplex) :
    KTComplex [⋀^Fin 1]→L[ℝ] ℝ :=
  ktPositiveAltOneCLM (ktActualChartFormCoefficients ktActualPositiveTheta x w)

/-- Globally exact on the same actual atlas, literally exterior
differentiating the normalized alternating one-covector. -/
theorem ktActualExactPositiveTwoForm_exact (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x w =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (ktActualPositiveThetaChartAltCoefficients x) w) := by
  have hn : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target :=
    (ktComplexChart x).open_target.mem_nhds hw
  have he : ktActualChartFormCoefficients ktActualPositiveTheta x =ᶠ[𝓝 w]
      ktPositivePrimitiveCoefficient :=
    hn.mono fun _ ht => ktActualPositiveTheta_chart_coefficient x ht
  have hd := (ktPositivePrimitiveCoefficient_hasFDerivAt w).congr_of_eventuallyEq he
  have hA : HasFDerivAt (ktActualPositiveThetaChartAltCoefficients x)
      (ktPositiveAltOneCLM.comp ktPositivePrimitiveDerivative) w :=
    ktPositiveAltOneCLM.hasFDerivAt.comp w hd
  rw [ktActualExactPositiveTwoForm_chart_coefficient x hw,hA.fderiv]
  rfl

theorem ktActualExactPositiveTwoForm_smooth : KTAtlasTwoFormSmooth ktActualExactPositiveTwoForm := by
  intro x
  have h : ContDiffOn ℝ ∞ (fun _ : KTComplex => ktExactPositiveChartTwoForm) (ktComplexChart x).target :=
    contDiffOn_const
  exact h.congr fun _ hw => ktActualExactPositiveTwoForm_chart_coefficient x hw

theorem ktActualExactPositiveTwoForm_closed : KTAtlasTwoFormClosed ktActualExactPositiveTwoForm := by
  intro x w hw
  have hn : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target :=
    (ktComplexChart x).open_target.mem_nhds hw
  have he : ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x =ᶠ[𝓝 w]
      (fun _ : KTComplex => ktExactPositiveChartTwoForm) :=
    hn.mono fun _ ht => ktActualExactPositiveTwoForm_chart_coefficient x ht
  have hd : fderiv ℝ (ktActualChartTwoFormCoefficients ktActualExactPositiveTwoForm x) w =
      fderiv ℝ (fun _ : KTComplex => ktExactPositiveChartTwoForm) w := he.fderiv_eq
  unfold ktActualChartTwoFormExteriorDerivative
  rw [hd,fderiv_const_apply]
  exact map_zero _

#print axioms ktExactPositiveChartTwoForm_eval
#print axioms ktExactPositiveChartTwoForm_transition
#print axioms ktActualExactPositiveTwoForm_chart_coefficient
#print axioms ktActualExactPositiveTwoForm_exact
#print axioms ktActualExactPositiveTwoForm_smooth
#print axioms ktActualExactPositiveTwoForm_closed

end CannasHarness.Ch17ActualKodairaThurston
