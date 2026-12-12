import CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
import CannasHarness.Chapter28ActualTransverseSubspaceFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedDiskFromSubspaceFrame
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockLinearFrameDisk
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualTransverseSubspaceFrame

variable {I J N E M:Type} [Fintype I] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "C" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance originalAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Native realization of both actual subspaces of the ambient
linear split: the passive subspace is retained itself, the true
complex weight frame is used on the active subspace. The actual
differential range of the resulting original disk is exactly the
sum and is complementary to U. No ambient linear embedding or
locally supplied equivariant disk is an input. -/
theorem exists_actualOriginalMarkedDisk_from_subspaceFrame
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*C)
    (hMark:∀c:C,(χ.symm c).val=actualMarkedActiveDiskMonomial B c)
    (U Y W:Submodule ℝ E) (hDisj:Disjoint Y W) (hComp:IsCompl U (Y⊔W))
    (e:(I→ℂ)≃L[ℝ]W)
    (hReal:∀(c:C)(y:Y),(mfderiv Iₘ Iₘ
      (ψ.action (actualMarkedActiveDiskMonomial B c)) p:E→L[ℝ]E) y.val=y.val)
    (hPhase:∀(c:C)(v:I→ℂ),(mfderiv Iₘ Iₘ
      (ψ.action (actualMarkedActiveDiskMonomial B c)) p:E→L[ℝ]E) (e v).val=
        (e (actualStockComplexRotation c v)).val) :
    let F := Y×(I→ℂ)
    let IFm := 𝓘(ℝ,F)
    ∃(r:ℝ)(hr:0<r)(s:actualStockFrameOpenBall F r→M),
      let z := actualStockFrameOpenBall_zero F r hr
      ContMDiff IFm Iₘ ∞ s ∧ Injective s ∧ s z=p ∧
      HasMFDerivAt IFm Iₘ s z (actualTransverseSubspaceFrame Y W e) ∧
      Injective (mfderiv IFm Iₘ s z:F→L[ℝ]E) ∧
      (mfderiv IFm Iₘ s z:F→L[ℝ]E).toLinearMap.range=Y⊔W ∧
      IsCompl U ((mfderiv IFm Iₘ s z:F→L[ℝ]E).toLinearMap.range) ∧
      ∀ (c:C)(x:actualStockFrameOpenBall F r),
        s (actualStockFrameOpenBall_rotate (actualStockTransverseRotation Y)
          (actualStockTransverseRotation_norm (Y:=Y)) r c x)=
          ψ.action (actualMarkedActiveDiskMonomial B c) (s x) := by
  let F := Y×(I→ℂ)
  let IFm := 𝓘(ℝ,F)
  let L := actualTransverseSubspaceFrame Y W e
  have hInj : Injective L := actualTransverseSubspaceFrame_injective Y W e hDisj
  have hAct (c:C) (x:F) :
      L (actualStockTransverseRotation Y c x)=
        (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B c)) p:E→L[ℝ]E) (L x) := by
    exact actualTransverseSubspaceFrame_intertwines Y W e _
      (actualStockComplexRotation c).toContinuousLinearMap (hReal c) (hPhase c) x
  obtain ⟨r,hr,s,hS,hI,hP,hJ,hActDisk⟩ :=
    exists_actualOriginalMarkedStabilizerDisk_from_linearSlice ψ p B χ hMark L hInj hAct
  let z := actualStockFrameOpenBall_zero F r hr
  have hDeriv : (mfderiv IFm Iₘ s z:F→L[ℝ]E)=L := hJ.mfderiv
  have hImage : (mfderiv IFm Iₘ s z:F→L[ℝ]E).toLinearMap.range=Y⊔W :=
    (congrArg (fun A:F→L[ℝ]E↦A.toLinearMap.range) hDeriv).trans
      (actualTransverseSubspaceFrame_range Y W e)
  refine ⟨r,hr,s,hS,hI,hP,hJ,?_,hImage,?_,hActDisk⟩
  · rwa [hDeriv]
  · rwa [hImage]

#print axioms exists_actualOriginalMarkedDisk_from_subspaceFrame
end CannasHarness.Chapter28ActualMarkedDiskFromSubspaceFrame
