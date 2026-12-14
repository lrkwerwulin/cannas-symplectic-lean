import CannasHarness.Chapter17ActualKodairaThurstonRealAtlasProjection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Ring

/-! The genuine real cotangent sections whose local primitives are the
nonsheared real coordinates in the original Kodaira–Thurston atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

noncomputable section
open Set Function Filter Topology ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTFormWeights := ℝ × ℝ × ℝ

def ktFormPairing (c u : KTFormWeights) : ℝ :=
  c.1 * u.1 + c.2.1 * u.2.1 + c.2.2 * u.2.2

/-- The actual linear differential of the real coordinate combination
a x₁ + b y₂ + c y₁ on the original covering phase space. -/
def ktRealCoordinateCovector (c : KTFormWeights) : Phase →L[ℝ] ℝ :=
  c.1 • ContinuousLinearMap.proj (0 : Fin 4) +
    c.2.1 • ContinuousLinearMap.proj (3 : Fin 4) +
    c.2.2 • ContinuousLinearMap.proj (2 : Fin 4)

theorem ktRealCoordinateCovector_apply (c : KTFormWeights) (z : Phase) :
    ktRealCoordinateCovector c z = ktFormPairing c (z 0,z 3,z 2) := rfl

def ktCoordinateChartPrimitive (c : KTFormWeights) : KTComplex → ℝ :=
  (ktRealCoordinateCovector c) ∘ ktRealCoordinates

theorem ktCoordinateChartPrimitive_contDiff (c : KTFormWeights) (n : ℕ∞ω) :
    ContDiff ℝ n (ktCoordinateChartPrimitive c) :=
  (ktRealCoordinateCovector c).contDiff.comp (ktRealCoordinates_realContDiff n)

theorem ktRealCoordinateCovector_deck (c : KTFormWeights) (γ : PrintedGamma) (z : Phase) :
    ktRealCoordinateCovector c (γ • z) =
      ktRealCoordinateCovector c z + ktRealCoordinateCovector c (γ • (0 : Phase)) := by
  rw [actual_gamma_smul_readout γ z,actual_gamma_smul_readout γ (0 : Phase)]
  simp only [ktRealCoordinateCovector_apply,affineDeck_eval_zero,affineDeck_eval_three,
    affineDeck_eval_two,Pi.zero_apply,zero_add,ktFormPairing]
  ring

theorem ktCoordinateChartPrimitive_deck (c : KTFormWeights) (γ : PrintedGamma) (w : KTComplex) :
    ktCoordinateChartPrimitive c (ktComplexDeck (printedGammaCoordinates.symm γ) w) =
      ktCoordinateChartPrimitive c w + ktRealCoordinateCovector c (γ • (0 : Phase)) := by
  have h := ktComplexCoordinates_affineDeck (printedGammaCoordinates.symm γ) (ktRealCoordinates w)
  rw [ktComplexCoordinates_rightInverse w] at h
  have hr : ktRealCoordinates (ktComplexDeck (printedGammaCoordinates.symm γ) w) =
      affineDeck (printedGammaCoordinates.symm γ) (ktRealCoordinates w) :=
    (congrArg ktRealCoordinates h).symm.trans (ktComplexCoordinates_leftInverse _)
  change ktRealCoordinateCovector c (ktRealCoordinates (ktComplexDeck
    (printedGammaCoordinates.symm γ) w)) = ktRealCoordinateCovector c (ktRealCoordinates w) + _
  rw [hr,← actual_gamma_smul_readout γ (ktRealCoordinates w),ktRealCoordinateCovector_deck]

/-- The actual chart covectors obey the real cotangent change law on every
genuine overlapping chart of the original fixed charted quotient. -/
theorem ktCoordinateChartCoefficients_transform (c : KTFormWeights) (x y : Phase)
    (w : KTComplex) (hw : w ∈ (ktComplexTransition x y).source) :
    fderiv ℝ (ktCoordinateChartPrimitive c) w =
      (fderiv ℝ (ktCoordinateChartPrimitive c) (ktComplexTransition x y w)).comp
        (fderiv ℝ (ktComplexTransition x y) w) := by
  let P := ktCoordinateChartPrimitive c
  let T : KTComplex → KTComplex := ktComplexTransition x y
  obtain ⟨γ,U,hU,hwU,_,hγ⟩ := ktComplexTransition_locally_actualDeck x y w hw
  let K := ktRealCoordinateCovector c (γ • (0 : Phase))
  have hE : P ∘ T =ᶠ[𝓝 w] fun r => P r + K := by
    filter_upwards [hU.mem_nhds hwU] with r hr
    change P (T r) = P r + K
    exact (congrArg P (hγ hr)).trans (ktCoordinateChartPrimitive_deck c γ r)
  have hT : ContDiffAt ℝ ω T w :=
    ((ktComplexTransition_contDiffOn x y ω).restrict_scalars ℝ).contDiffAt
      ((ktComplexTransition x y).open_source.mem_nhds hw)
  have hP : ContDiffAt ℝ ω P (T w) := (ktCoordinateChartPrimitive_contDiff c ω).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hC := ((hP.differentiableAt hn).hasFDerivAt.comp w
      (hT.differentiableAt hn).hasFDerivAt).fderiv
  exact ((hE.fderiv_eq).trans (fderiv_add_const K)).symm.trans hC

/-- This is the actual native tangent covector in the preferred chart,
with all other original chart representations derived below. -/
def ktActualCoordinateForm (c : KTFormWeights) (q : ActualKTQuotient) :
    TangentSpace KTRealAtlasModel q →L[ℝ] ℝ :=
  fderiv ℝ (ktCoordinateChartPrimitive c) (chartAt KTComplex q q)

def ktActualDX1 := ktActualCoordinateForm (1,0,0)
def ktActualDY2 := ktActualCoordinateForm (0,1,0)
def ktActualDY1 := ktActualCoordinateForm (0,0,1)

abbrev KTNativeOneForm := (q : ActualKTQuotient) → TangentSpace KTRealAtlasModel q →L[ℝ] ℝ

def ktActualChartFormCoefficients (α : KTNativeOneForm) (x : Phase) (w : KTComplex) :
    KTComplex →L[ℝ] ℝ :=
  (α ((ktComplexChart x).symm w)).comp
    (fderiv ℝ (chartAt KTComplex ((ktComplexChart x).symm w) ∘ (ktComplexChart x).symm) w)

theorem ktActualCoordinateChartCoefficients_eq_fderiv (c : KTFormWeights) (x : Phase)
    {w : KTComplex} (hw : w ∈ (ktComplexChart x).target) :
    ktActualChartFormCoefficients (ktActualCoordinateForm c) x w =
      fderiv ℝ (ktCoordinateChartPrimitive c) w := by
  let q := (ktComplexChart x).symm w
  have hy : chartAt KTComplex q ∈ Set.range ktComplexChart := chart_mem_atlas KTComplex q
  obtain ⟨y,hy⟩ := hy
  have hq : q ∈ (ktComplexChart y).source := by
    rw [hy]
    exact mem_chart_source KTComplex q
  have hxy : w ∈ (ktComplexTransition x y).source := by
    rw [ktComplexTransition,OpenPartialHomeomorph.trans_source]
    exact ⟨hw,hq⟩
  change (fderiv ℝ (ktCoordinateChartPrimitive c) (chartAt KTComplex q q)).comp
    (fderiv ℝ (chartAt KTComplex q ∘ (ktComplexChart x).symm) w) = _
  rw [← hy]
  exact (ktCoordinateChartCoefficients_transform c x y w hxy).symm

def KTAtlasOneFormSmooth (α : KTNativeOneForm) : Prop :=
  ∀ x, ContDiffOn ℝ ∞ (ktActualChartFormCoefficients α x) (ktComplexChart x).target

def ktActualChartExteriorDerivative (α : KTNativeOneForm) (x : Phase) (w u v : KTComplex) : ℝ :=
  fderiv ℝ (ktActualChartFormCoefficients α x) w u v -
    fderiv ℝ (ktActualChartFormCoefficients α x) w v u

def KTAtlasOneFormClosed (α : KTNativeOneForm) : Prop :=
  ∀ x w, w ∈ (ktComplexChart x).target → ∀ u v, ktActualChartExteriorDerivative α x w u v = 0

theorem ktActualCoordinateForm_smooth (c : KTFormWeights) :
    KTAtlasOneFormSmooth (ktActualCoordinateForm c) := by
  intro x
  have h : ContDiff ℝ ∞ (fderiv ℝ (ktCoordinateChartPrimitive c)) :=
    (ktCoordinateChartPrimitive_contDiff c ω).fderiv_right le_top
  exact h.contDiffOn.congr fun _ hw => ktActualCoordinateChartCoefficients_eq_fderiv c x hw

theorem ktActualCoordinateForm_closed (c : KTFormWeights) :
    KTAtlasOneFormClosed (ktActualCoordinateForm c) := by
  intro x w hw u v
  have hnh : ∀ᶠ t in 𝓝 w, t ∈ (ktComplexChart x).target := (ktComplexChart x).open_target.mem_nhds hw
  have he : ktActualChartFormCoefficients (ktActualCoordinateForm c) x =ᶠ[𝓝 w]
      fderiv ℝ (ktCoordinateChartPrimitive c) :=
    hnh.mono fun _ h => ktActualCoordinateChartCoefficients_eq_fderiv c x h
  unfold ktActualChartExteriorDerivative
  rw [he.fderiv_eq]
  exact sub_eq_zero.mpr
    ((ktCoordinateChartPrimitive_contDiff c ω).contDiffAt.isSymmSndFDerivAt_of_omega.eq u v)

#print axioms ktCoordinateChartPrimitive_deck
#print axioms ktCoordinateChartCoefficients_transform
#print axioms ktActualCoordinateChartCoefficients_eq_fderiv
#print axioms ktActualCoordinateForm_smooth
#print axioms ktActualCoordinateForm_closed

end CannasHarness.Ch17ActualKodairaThurston
