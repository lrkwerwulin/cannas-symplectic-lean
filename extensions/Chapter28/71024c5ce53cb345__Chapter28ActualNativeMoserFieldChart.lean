import CannasHarness.Chapter28ActualNativeMoserInverseField

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualNativeMoserFieldChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualLocalNativeComparisonClosed
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- The actual chart coordinate of the original native vector
field is the one given by its genuine chart derivative. -/
def actualNativeMoserFieldChartValue (P:ℝ→Form E M 2) (α:Form E M 1)
    (p:M) (z:ℝ×E) : E :=
  let q := (chartAt E p).symm z.2
  let A : E→L[ℝ]E := mfderiv Iₘ Iₘ (chartAt E p:M→E) q
  A (actualNativeMoserInverseField P α z.1 q)

/-- Compute the original chart field by the literal inverse of
the two-form in the same chart, using the true inverse derivative. -/
theorem actualNativeMoserFieldChartValue_eq
    (P:ℝ→Form E M 2) (α:Form E M 1) (p:M) (t:ℝ) (y:E)
    (hy:y∈(chartAt E p).target)
    (hND:actualNativeComparisonPointRadicalZero (P t) ((chartAt E p).symm y)) :
    actualNativeMoserFieldChartValue P α p (t,y)=
      (Form.inChart (P t) p y).curryLeft.inverse (-(Form.inChart α p y)) := by
  let c := chartAt E p
  let q := c.symm y
  let D : E≃L[ℝ]E := (mdifferentiable_chart (I:=Iₘ) p).symm.mfderiv hy
  let A : A₂ := P t q
  let b : A₁ := α q
  let X := actualNativeMoserInverseField P α t q
  have hR : radicalZero (Form.inChart (P t) p y) := (actualNativeRadicalZero_inChart (P t) p y hy).2 hND
  have hD : (mfderiv Iₘ Iₘ (c:M→E) q:E→L[ℝ]E)=D.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hX : A.curryLeft X=-b := actualNativeMoserInverseField_contraction P α t q hND
  change (mfderiv Iₘ Iₘ (c:M→E) q:E→L[ℝ]E) X=
    (Form.inChart (P t) p y).curryLeft.inverse (-(Form.inChart α p y))
  rw [hD]
  symm
  apply (actualMoserCurryInvertible (Form.inChart (P t) p y) hR).inverse_apply_eq.mpr
  symm
  change (A.compContinuousLinearMap D.toContinuousLinearMap).curryLeft (D.symm X)=
    -(b.compContinuousLinearMap D.toContinuousLinearMap)
  rw [curryLeft_compContinuousLinearMap]
  have hDX : D.toContinuousLinearMap (D.symm X)=X := D.apply_symm_apply X
  rw [hDX,hX]
  ext w
  rfl

/-- Native chart coefficients of the ORIGINAL Moser vector field
are jointly smooth on every actual nondegenerate chart domain. -/
theorem actualNativeMoserFieldChartValue_contDiffOn
    (P:ℝ→Form E M 2) (α:Form E M 1) (p:M) (U:Set (ℝ×E))
    (hy:∀z∈U,z.2∈(chartAt E p).target)
    (hND:∀z∈U,actualNativeComparisonPointRadicalZero (P z.1) ((chartAt E p).symm z.2))
    (hP:ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart (P z.1) p z.2) U)
    (hα:ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart α p z.2) U) :
    ContDiffOn ℝ ∞ (actualNativeMoserFieldChartValue P α p) U := by
  have hC (z:ℝ×E) (hz:z∈U) : radicalZero (Form.inChart (P z.1) p z.2) :=
    (actualNativeRadicalZero_inChart (P z.1) p z.2 (hy z hz)).2 (hND z hz)
  exact (actualMoserContractionInverse_contDiffOn U _ _ hP hα hC).congr
    (fun z hz↦actualNativeMoserFieldChartValue_eq P α p z.1 z.2 (hy z hz) (hND z hz))

variable {F N:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Apply the true inverse field to the original affine pencil
and the literal local primitive. Smoothness of the original
primitive outside the given physical open domain is not needed. -/
theorem actualOriginalComparisonMoserChart_contDiffOn
    (C:PartialDiffeomorph Iₘ 𝓘(ℝ,F) M N ∞) (A:Form E M 2) (B:Form F N 2)
    (hA:A.IsSmooth) (hB:B.IsSmooth) (α:Form E M 1) (O:Set M)
    (hα:∀p:M,ContDiffOn ℝ ∞ (Form.inChart α p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O))
    (p:M) :
    let P := actualNativeComparisonAffinePencil C A B
    let U := {z:ℝ×E|z.2∈(chartAt E p).target ∧ (z.1,(chartAt E p).symm z.2)∈actualNativeComparisonPencilOpenLocus C A B ∧
      (chartAt E p).symm z.2∈O}
    ContDiffOn ℝ ∞ (actualNativeMoserFieldChartValue P α p) U := by
  let P := actualNativeComparisonAffinePencil C A B
  let U := {z:ℝ×E|z.2∈(chartAt E p).target ∧ (z.1,(chartAt E p).symm z.2)∈actualNativeComparisonPencilOpenLocus C A B ∧
    (chartAt E p).symm z.2∈O}
  have hP : ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart (P z.1) p z.2) U :=
    (actualNativeComparisonAffinePencil_jointSmooth C A B hA hB p).mono
      (fun z hz↦⟨mem_univ _,hz.1,hz.2.1.1⟩)
  have hα' : ContDiffOn ℝ ∞ (fun z:ℝ×E↦Form.inChart α p z.2) U :=
    (hα p).comp contDiff_snd.contDiffOn (fun _ hz↦⟨hz.1,hz.2.2⟩)
  exact actualNativeMoserFieldChartValue_contDiffOn P α p U (fun _ hz↦hz.1) (fun _ hz↦hz.2.1.2) hP hα'

end CannasHarness.Chapter28ActualNativeMoserFieldChart
