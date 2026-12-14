import CannasHarness.Chapter17ActualKodairaThurstonCompatibleAtlasCoordinateForms
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

/-! The real one-form y₁ dy₂ − dx₂ genuinely descends under the original
deck shear. Its derivative has the relevant positive sign in the
existing ζ coordinate of the author's actual manifold example. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

def ktPositiveZetaRe : KTComplex →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

def ktPositiveZetaIm : KTComplex →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

def ktPositiveEtaRe : KTComplex →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

def ktPositivePrimitiveCoefficient (w : KTComplex) : KTComplex →L[ℝ] ℝ :=
  w.1.re • ktPositiveZetaIm - ktPositiveEtaRe

theorem ktPositivePrimitiveCoefficient_eval (w u : KTComplex) :
    ktPositivePrimitiveCoefficient w u = w.1.re*u.1.im-u.2.re := rfl

def ktPositivePrimitiveDerivative : KTComplex →L[ℝ] (KTComplex →L[ℝ] ℝ) :=
  ktPositiveZetaRe.smulRight ktPositiveZetaIm

theorem ktPositivePrimitiveDerivative_eval (u v : KTComplex) :
    ktPositivePrimitiveDerivative u v = u.1.re*v.1.im := rfl

theorem ktPositivePrimitiveCoefficient_hasFDerivAt (w : KTComplex) :
    HasFDerivAt ktPositivePrimitiveCoefficient ktPositivePrimitiveDerivative w := by
  exact ktPositivePrimitiveDerivative.hasFDerivAt.sub_const ktPositiveEtaRe

theorem ktPositivePrimitiveCoefficient_contDiff : ContDiff ℝ ∞ ktPositivePrimitiveCoefficient := by
  have hh : ContDiff ℝ ∞ (fun w : KTComplex => ktPositivePrimitiveDerivative w) :=
    ktPositivePrimitiveDerivative.contDiff
  exact hh.sub contDiff_const

/-- Exact value and real differential of the same original affine deck
map both enter the invariance of this nonconstant one-form. -/
theorem ktPositivePrimitiveCoefficient_deck (g : Coordinates) (w : KTComplex) :
    (ktPositivePrimitiveCoefficient (ktComplexDeck g w)).comp
      ((ktComplexDeckLinear g).restrictScalars ℝ) = ktPositivePrimitiveCoefficient w := by
  apply ContinuousLinearMap.ext
  intro u
  change ktPositivePrimitiveCoefficient (ktComplexDeck g w) (ktComplexDeckLinear g u) =
    ktPositivePrimitiveCoefficient w u
  rw [ktPositivePrimitiveCoefficient_eval,ktPositivePrimitiveCoefficient_eval,ktComplexDeckLinear_apply]
  simp [ktComplexDeck,Complex.mul_re,Complex.mul_im]
  ring

theorem ktPositivePrimitiveCoefficient_transition (x y : Phase) (w : KTComplex)
    (hw : w ∈ (ktComplexTransition x y).source) :
    (ktPositivePrimitiveCoefficient (ktComplexTransition x y w)).comp
      (fderiv ℝ (ktComplexTransition x y) w) = ktPositivePrimitiveCoefficient w := by
  obtain ⟨γ,U,hU,hwU,_,he⟩ := ktComplexTransition_locally_actualDeck x y w hw
  let g := printedGammaCoordinates.symm γ
  have hE : (ktComplexTransition x y : KTComplex → KTComplex) =ᶠ[𝓝 w] ktComplexDeck g := by
    have hn : ∀ᶠ z in 𝓝 w, z ∈ U := hU.mem_nhds hwU
    exact hn.mono fun _ hz => he hz
  have hd : HasFDerivAt (ktComplexTransition x y) ((ktComplexDeckLinear g).restrictScalars ℝ) w :=
    ((ktComplexDeck_hasFDerivAt g w).restrictScalars ℝ).congr_of_eventuallyEq hE
  have hV : ktComplexTransition x y w = ktComplexDeck g w := he hwU
  rw [hV,hd.fderiv]
  exact ktPositivePrimitiveCoefficient_deck g w

/-- The real one-form is placed on the native tangent spaces of the
actual quotient, in its existing preferred charts. -/
def ktActualPositiveTheta : KTNativeOneForm :=
  fun q => ktPositivePrimitiveCoefficient (chartAt KTComplex q q)

theorem ktActualPositiveTheta_chart_coefficient (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartFormCoefficients ktActualPositiveTheta x w = ktPositivePrimitiveCoefficient w := by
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
  change (ktPositivePrimitiveCoefficient (C q)).comp
    (fderiv ℝ (C ∘ (ktComplexChart x).symm) w) = ktPositivePrimitiveCoefficient w
  rw [← hy]
  exact ktPositivePrimitiveCoefficient_transition x y w hxy

theorem ktActualPositiveTheta_smooth : KTAtlasOneFormSmooth ktActualPositiveTheta := by
  intro x
  exact ktPositivePrimitiveCoefficient_contDiff.contDiffOn.congr
    fun _ ht => ktActualPositiveTheta_chart_coefficient x ht

/-- The ordinary real exterior derivative on every original chart has
the signed full alternating xy pairing of d Re ζ∧d Im ζ. -/
theorem ktActualPositiveTheta_chart_exterior (x : Phase) {w : KTComplex}
    (hw : w ∈ (ktComplexChart x).target) (u v : KTComplex) :
    ktActualChartExteriorDerivative ktActualPositiveTheta x w u v =
      u.1.re*v.1.im-u.1.im*v.1.re := by
  have hn : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target :=
    (ktComplexChart x).open_target.mem_nhds hw
  have he : ktActualChartFormCoefficients ktActualPositiveTheta x =ᶠ[𝓝 w]
      ktPositivePrimitiveCoefficient :=
    hn.mono fun _ ht => ktActualPositiveTheta_chart_coefficient x ht
  have hd : fderiv ℝ (ktActualChartFormCoefficients ktActualPositiveTheta x) w =
      fderiv ℝ ktPositivePrimitiveCoefficient w := he.fderiv_eq
  unfold ktActualChartExteriorDerivative
  rw [hd,(ktPositivePrimitiveCoefficient_hasFDerivAt w).fderiv,
    ktPositivePrimitiveDerivative_eval,ktPositivePrimitiveDerivative_eval]
  ring

#print axioms ktPositivePrimitiveCoefficient_hasFDerivAt
#print axioms ktPositivePrimitiveCoefficient_deck
#print axioms ktPositivePrimitiveCoefficient_transition
#print axioms ktActualPositiveTheta_chart_coefficient
#print axioms ktActualPositiveTheta_smooth
#print axioms ktActualPositiveTheta_chart_exterior

end CannasHarness.Ch17ActualKodairaThurston
