import CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior
import CannasHarness.Chapter28ActualMarkedOriginalSliceAction
import CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange

variable {D F E G H M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H]
  [TopologicalSpace M] [ChartedSpace E M]

variable (ψ : SmoothAction D G E M) (ι : H→*G) (hι : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,D) ∞ ι)

/-- Literal restriction of the original action along the actual marked
homomorphism. The derivative is still the ORIGINAL element's native jet. -/
def actualMarkedSubgroupAction : SmoothAction F H E M where
  action h q := ψ.action (ι h) q
  one q := by rw [map_one,ψ.one]
  mul h k q := by rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp ((hι.comp contMDiff_fst).prodMk contMDiff_snd)


theorem actualMarkedSubgroupAction_apply (h : H) (q : M) :
    (actualMarkedSubgroupAction ψ ι hι).action h q=ψ.action (ι h) q:=rfl

variable [CompleteSpace E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]

variable (p : M) (hp : ∀ h : H,ψ.action (ι h) p=p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : H)(w : W),fixedTangentRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp h w.val∈W)

/-- Original effectiveness and connectedness imply faithfulness on the
actual marked slice, once its two actual paired summands are fixed.
This uses the whole ambient original native derivative, not merely the
action restricted to the orbit or to the linear slice. -/
theorem actualOriginalMarkedSlice_faithful_of_fixed_summands
    (hιi : Injective ι) (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1)
    (B : BilinForm ℝ E) (U T : Submodule ℝ E)
    (hUW : U⊔W=B.orthogonal U) (hUd : Disjoint U W) (hT : IsCompl T (B.orthogonal U))
    (hUF : ∀ (h : H)(u : U),(fixedTangentRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp) h u.val=u.val)
    (hTF : ∀ (h : H)(t : T),(fixedTangentRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp) h t.val=t.val) :
    Injective (actualMarkedOriginalSliceRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp W hW) := by
  apply (injective_iff_map_eq_one (actualMarkedOriginalSliceRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp W hW)).2
  intro h he
  have hWf (w : W) : (actualMarkedOriginalSliceRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp W hW) h w=w := by
    rw [he]
    rfl
  have hJ := actualMarkedOriginalSlice_trivial_implies_ambient (actualMarkedSubgroupAction ψ ι hι) p hp W hW B U T
    hUW hUd hT h (hUF h) (hTF h) hWf
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action (ι h)) p : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E at hJ
  have hg : ι h=1 := hEff (ι h)
    (actualOriginalCompactElement_nativeJet_global ψ (ι h) p (hp h) hJ)
  exact hιi (hg.trans ι.map_one.symm)

variable {L C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [Group L] [TopologicalSpace L] [ChartedSpace C L]

/-- The real free-complement orbit jet supplies the first fixed
summand. There is no supplied faithfulness or full original jet
hypothesis on the marked stabilizer. -/
theorem actualOriginalMarkedOrbitSlice_faithful
    (hιi : Injective ι) (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1)
    (a : SmoothAction C L E M)
    (hComm : ∀ (h : H)(l : L)(q : M),
      ψ.action (ι h) (a.action l q)=a.action l (ψ.action (ι h) q))
    (B : BilinForm ℝ E) (T : Submodule ℝ E)
    (hUW : (actualMarkedOrbitJet a p).toLinearMap.range⊔W=
      B.orthogonal (actualMarkedOrbitJet a p).toLinearMap.range)
    (hUd : Disjoint (actualMarkedOrbitJet a p).toLinearMap.range W)
    (hT : IsCompl T (B.orthogonal (actualMarkedOrbitJet a p).toLinearMap.range))
    (hTF : ∀ (h : H)(t : T),(fixedTangentRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp) h t.val=t.val) :
    Injective (actualMarkedOriginalSliceRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp W hW) := by
  let o : L→M := fun l↦a.action l p
  have ho : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,E) ∞ o := a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hf (h : H)(l : L) : (actualMarkedSubgroupAction ψ ι hι).action h (o l)=o l :=
    (hComm h l p).trans (congrArg (a.action l) (hp h))
  have hUF (h : H)(u : (actualMarkedOrbitJet a p).toLinearMap.range) :
      (fixedTangentRepresentation (actualMarkedSubgroupAction ψ ι hι) p hp) h u.val=u.val := by
    exact (actualFixedOrbitRange_le_fixedTangent (actualMarkedSubgroupAction ψ ι hι) p hp o (1:L) (a.one p) ho hf u.property) h
  exact actualOriginalMarkedSlice_faithful_of_fixed_summands ψ ι hι p hp W hW
    hιi hEff B _ T hUW hUd hT hUF hTF

end CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
