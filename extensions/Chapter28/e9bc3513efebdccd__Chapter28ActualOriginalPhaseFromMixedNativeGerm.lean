import CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
import CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
import CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
open CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
  [MulAction (K→Circle) M]
local notation "G₀" => StockMixedGroup I J
local notation "M₀" => StockMixedCell I J
local notation "P₀" => ComplexRadiusProduct I (J→ℝ)
local notation "D₀" => RadiusProduct I (J→ℝ)
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴾ" => 𝓘(ℝ,P₀)
local notation "Iᴹ" => (𝓘(ℝ,CircleProductModel J).prod Iᴾ)

/-- Produce an actual original point-local relative phase by native
extraction in a genuine marked mixed window, and transport its true
relative smoothness through the literal affine moment coordinates
and literal integer character marking. No input phase representative,
choice of branch, or original seam outside the actual window. -/
theorem exists_actualOriginalRelativeLocalPhase_of_mixedNativeGerm
    (ν : M→V) (f : M→M) (S O W : Set V) (q : V)
    (hW : IsOpen W) (hq : q∈W) (hWO : W⊆O)
    (U : Set (J→ℝ)) (hU : IsOpen U) (r : ℝ) (hr : 0<r)
    (A : V→L[ℝ]D₀) (c : D₀)
    (hRange : MapsTo (fun x↦A x+c) (S∩W) (finiteHalfSquaredRadiusBox U r))
    (B : J⊕I→K→ℤ) (j : M₀→M) (F : M₀→M₀)
    (hF : letI := standardCircleProductChartedSpace J
      ContMDiffOn Iᴹ Iᴹ ∞ F (actualMixedSeamWindow U r))
    (hMom : ∀ p∈actualMixedSeamWindow U r,actualMixedMoment (F p)=actualMixedMoment p)
    (hEq : ∀p∈actualMixedSeamWindow U r,∀a : G₀,F (stockMixedAct a p)=stockMixedAct a (F p))
    (hMark : ∀p∈actualMixedSeamWindow U r,∀a : G₀,
      j (stockMixedAct a p)=actualMixedIntegerMarking B a • j p)
    (hOriginal : ∀ y,ν y∈W→∃p∈actualMixedSeamWindow U r,
      j p=y ∧ j (F p)=f y ∧ finiteComplexSquaredRadius p.2=A (ν y)+c) :
    Nonempty (ActualRelativeLocalPhase ν f S O q) := by
  obtain ⟨a,hFrees,hActive,hA⟩ := exists_actualNativeMixedSeamRelativePhase F U hU r hr hF hMom hEq
  let a' : V→G₀ := a ∘ (fun t↦A t+c)
  have hAff : ContDiff ℝ ∞ (fun t↦A t+c) := A.contDiff.add contDiff_const
  have hF' (k : J) : ContDiffOn ℝ ∞ (fun t↦((a' t).1 k:ℂ)) (S∩W) :=
    (hFrees k).comp hAff.contDiffOn hRange
  have hA' (k : I) : ContDiffOn ℝ ∞ (fun t↦((a' t).2 k:ℂ)) (S∩W) :=
    (hActive k).comp hAff.contDiffOn hRange
  refine ⟨⟨W,hW,hq,hWO,fun t↦actualMixedIntegerMarking B (a' t),?_,?_⟩⟩
  · exact actualMixedIntegerMarking_contDiffOn B a' (S∩W) hF' hA'
  · intro y hy
    obtain ⟨p,hp,hy₀,hy₁,hq₀⟩ := hOriginal y hy
    have h := congrArg j (hA p hp)
    rw [hy₁,hMark p hp,hy₀,hq₀] at h
    exact h
end CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm
