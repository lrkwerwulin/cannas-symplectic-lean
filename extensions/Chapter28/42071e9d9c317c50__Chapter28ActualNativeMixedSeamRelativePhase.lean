import CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J : Type} [Fintype I] [Fintype J]
local notation "X" => (J→ℝ)
local notation "P₀" => ComplexRadiusProduct I X
local notation "D₀" => RadiusProduct I X
local notation "M₀" => StockMixedCell I J
local notation "G₀" => StockMixedGroup I J
local notation "Iᴾ" => 𝓘(ℝ,P₀)
local notation "Iᴹ" => (𝓘(ℝ,CircleProductModel J).prod Iᴾ)

/-- Both actual seam slices inherit their ordinary smoothness from
the literal native mixed-model map, by the real identity-angle section
and the exact stock circle and complex coordinate projections. -/
theorem actualNativeMixedSeamSlices_contDiffOn
    (F : M₀→M₀) (U : Set X) (r : ℝ)
    (hF : letI := standardCircleProductChartedSpace J
      ContMDiffOn Iᴹ Iᴹ ∞ F (actualMixedSeamWindow U r)) :
    (∀ j,ContDiffOn ℝ ∞ (fun p=>(actualMixedSeamFreeSlice F p j:ℂ)) (finiteComplexDiskBox U r)) ∧
    ContDiffOn ℝ ∞ (actualMixedSeamCollapsedSlice F) (finiteComplexDiskBox U r) := by
  letI := standardCircleProductChartedSpace J
  let e : P₀→M₀ := fun p↦(1,p)
  have he : ContMDiff Iᴾ Iᴹ ∞ e := contMDiff_const.prodMk contMDiff_id
  have hInto : MapsTo e (finiteComplexDiskBox U r) (actualMixedSeamWindow U r) :=
    fun _ hp↦⟨mem_univ _,hp⟩
  have hSeam : ContMDiffOn Iᴾ Iᴹ ∞ (F∘e) (finiteComplexDiskBox U r) :=
    hF.comp he.contMDiffOn hInto
  constructor
  · intro j
    let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℂ) j
    have hθ : ContMDiff Iᴹ 𝓘(ℝ,ℂ) ∞ (fun p : M₀↦(p.1 j:ℂ)) :=
      L.contDiff.contMDiff.comp ((standardCircleProduct_complex_coe_contMDiff J).comp contMDiff_fst)
    exact contMDiffOn_iff_contDiffOn.mp (hθ.comp_contMDiffOn hSeam)
  · let L := ContinuousLinearMap.snd ℝ X (I→ℂ)
    have hZ : ContMDiff Iᴹ 𝓘(ℝ,I→ℂ) ∞ (fun p : M₀↦p.2.2) :=
      L.contDiff.contMDiff.comp contMDiff_snd
    exact contMDiffOn_iff_contDiffOn.mp (hZ.comp_contMDiffOn hSeam)

variable [DecidableEq I]

/-- Genuinely extract the actual relative C∞ seam from any smooth
equivariant moment-preserving map in the true mixed model. This covers
free coordinates and simultaneously arbitrarily many collapsed
coordinates. The original manifolds' identification with this mixed
symplectic model is a separate geometric input. -/
theorem exists_actualNativeMixedSeamRelativePhase
    (F : M₀→M₀) (U : Set X) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
    (hF : letI := standardCircleProductChartedSpace J
      ContMDiffOn Iᴹ Iᴹ ∞ F (actualMixedSeamWindow U r))
    (hMom : ∀ p∈actualMixedSeamWindow U r,actualMixedMoment (F p)=actualMixedMoment p)
    (hEq : ∀p∈actualMixedSeamWindow U r,∀t : G₀,F (stockMixedAct t p)=stockMixedAct t (F p)) :
    ∃ a : D₀→G₀,
      (∀ j,ContDiffOn ℝ ∞ (fun z=>(a z).1 j |>.val) (finiteHalfSquaredRadiusBox U r)) ∧
      (∀ i,ContDiffOn ℝ ∞ (fun z=>(a z).2 i |>.val) (finiteHalfSquaredRadiusBox U r)) ∧
      (∀p∈actualMixedSeamWindow U r,F p=stockMixedAct (a (finiteComplexSquaredRadius p.2)) p) := by
  obtain ⟨hFree,hCollapsed⟩ := actualNativeMixedSeamSlices_contDiffOn F U r hF
  exact exists_actualMixedSeamRelativePhase F U hU r hr hFree hCollapsed hMom hEq
end CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
