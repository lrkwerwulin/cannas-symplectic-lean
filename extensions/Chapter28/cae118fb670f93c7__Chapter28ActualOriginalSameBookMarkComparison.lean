import CannasHarness.Chapter28ActualOriginalLiteralBookRawTube

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalSameBookMarkComparison
open CannasHarness.Chapter28ActualOriginalLiteralBookRawTube
open CannasHarness.Chapter28ActualOriginalBookWholeOrbitFullJet
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualOriginalRawFreePairing
open CannasHarness.Chapter28ActualOriginalStockFullProductJetTube
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalPrimitiveAxisDrops
open CannasHarness.Chapter28ActualOriginalIntegralClockSupport
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge
open CannasHarness.Chapter28ActualOriginalCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualNativeBookActiveFactors
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualStockLinearFrameDisk
open CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
open CannasHarness.Chapter28ActualOriginalBookTransverseLinearFrame

variable {I J N E M:Type} [Fintype I] [Fintype J] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) C := standardCircleProductChartedSpace I
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas (Y:Submodule ℝ E) :
    ChartedSpace (D×(Y×(I→ℂ))) (L×(Y×(I→ℂ))) :=
  prodChartedSpace D L (Y×(I→ℂ)) (Y×(I→ℂ))

variable {I₀ J₀ F₀:Type} [Fintype I₀] [DecidableEq I₀] [PreconnectedSpace M] [CompactSpace M]

variable {E' M':Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M']
  [T2Space M'] [CompactSpace M']
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The marked original is compared to a genuine supplied raw
tube in the same physical mark. The ORIGINAL side supplies neither
a chart nor a phase-stratum surrogate. The neighborhoods on both
sides are literal full inverse images of one open moment window. -/
theorem exists_actualOriginalToSameBookMarkSaturatedComparison
    (ψ:SmoothAction Dɢ G E M) (p:M) (C₀:Basis (I₀⊕J₀) ℤ (N→ℤ))
    (χ₀:ψ.stabilizer p≃*(I₀→Circle))
    (hMark₀:∀a:I₀→Circle,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F₀→(N→ℝ)) (bound:F₀→ℝ) (rows:Finset F₀) (idx:I→F₀)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:I,idx i∈rows) (hRow:∀i:I,R (Sum.inl i)=ν (idx i))
    (hAct:∀i:I,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx)
    {Y':Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
    (ψ':SmoothAction Dɢ G E' M') (Ω':SymplecticForm E' M') (μ':M'→D★)
    (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (A':ActualRawMarkedStockTube (Y:=Y') B R ψ' Ω')
    (hSame:μ p=μ' (A'.chart (1,0)))
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (A'.chart (1,0))}:Set D★))) :
    ∃ (O:Set D★)(e:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ p∈O ∧ e.source=μ ⁻¹' O ∧ e.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ.action g x∈e.source ∧ e (ψ.action g x)=ψ'.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ'.action g y∈e.target) ∧
      ∀x∈e.source,μ' (e x)=μ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') Ω'.form x=Ω.form x := by
  obtain ⟨Y,χ,A,hMark,hBase,_hOrb,_hInv⟩ :=
    exists_actualOriginalLiteralBookRawTube ψ p C₀ χ₀ hMark₀ Ω μ hψ hμ hEff hToric
      hCv hConn ν bound rows idx B R hR hImage hIdx hRow hAct hCover
  have hVal : μ (A.chart (1,0))=μ' (A'.chart (1,0)) :=
    (congrArg μ hBase).trans hSame
  have hCenter : IsPreconnected (μ ⁻¹' ({μ (A.chart (1,0))}:Set D★)) := by
    rw [hBase]
    exact hConn
  obtain ⟨O,e,hO,hQ,hS,hT,hEq,hI,hRemainder⟩ :=
    exists_actualRawStockMarkedSaturatedComparison B R hR (ψ.stabilizer p) χ hMark
      ψ Ω hψ μ hμ ψ' Ω' hψ' μ' hμ' A A' hVal hCenter hConn'
  rw [hBase] at hQ
  exact ⟨O,e,hO,hQ,hS,hT,hEq,hI,hRemainder⟩

variable {I₁ J₁:Type} [Fintype I₁] [DecidableEq I₁] [PreconnectedSpace M']

/-- Genuine local uniqueness at a common marked moment value for
two original toric systems. Both original charts and the local
comparison are constructed. The equal finite half-space images,
full active integral basis, original initial stabilizer marks,
convexity, and center-fiber preconnectedness remain explicit.
This is local and does not construct a global glue. -/
theorem exists_actualTwoOriginalsSameBookMarkSaturatedComparison
    (ψ:SmoothAction Dɢ G E M) (p:M) (C₀:Basis (I₀⊕J₀) ℤ (N→ℤ))
    (χ₀:ψ.stabilizer p≃*(I₀→Circle))
    (hMark₀:∀a:I₀→Circle,(χ₀.symm a).val=actualMarkedActiveDiskMonomial C₀ a)
    (Ω:SymplecticForm E M) (μ:M→D★) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀x:M,ψ.action g x=x)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hCv:Convex ℝ (range μ)) (hConn:IsPreconnected (μ ⁻¹' ({μ p}:Set D★)))
    (ν:F₀→(N→ℝ)) (bound:F₀→ℝ) (rows:Finset F₀) (idx:I→F₀)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (hR:∀i,realIntegerLatticePoint (B i)=R i)
    (hImage:range (actualOriginalActiveFaceMoment μ)=finiteHalfspacePolytope ν bound rows)
    (hIdx:∀i:I,idx i∈rows) (hRow:∀i:I,R (Sum.inl i)=ν (idx i))
    (hAct:∀i:I,actualOriginalActiveFaceMoment μ p (ν (idx i))=bound (idx i))
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx)
    (ψ':SmoothAction Dɢ G E' M') (q:M') (C₁:Basis (I₁⊕J₁) ℤ (N→ℤ))
    (χ₁:ψ'.stabilizer q≃*(I₁→Circle))
    (hMark₁:∀a:I₁→Circle,(χ₁.symm a).val=actualMarkedActiveDiskMonomial C₁ a)
    (Ω':SymplecticForm E' M') (μ':M'→D★) (hψ':ψ'.IsSymplectic Ω') (hμ':IsMomentMap ψ' Ω' μ')
    (hEff':∀g:G,(∀x:M',ψ'.action g x=x)→g=1) (hToric':finrank ℝ E'=2*Fintype.card N)
    (hCv':Convex ℝ (range μ')) (hConn':IsPreconnected (μ' ⁻¹' ({μ' q}:Set D★)))
    (hImage':range (actualOriginalActiveFaceMoment μ')=finiteHalfspacePolytope ν bound rows)
    (hSame:μ p=μ' q) :
    ∃ (O:Set D★)(e:PartialDiffeomorph Iₘ Iₘ' M M' ∞),
      IsOpen O ∧ μ p∈O ∧ e.source=μ ⁻¹' O ∧ e.target=μ' ⁻¹' O ∧
      (∀g:G,∀x∈e.source,ψ.action g x∈e.source ∧ e (ψ.action g x)=ψ'.action g (e x)) ∧
      (∀g:G,∀y∈e.target,ψ'.action g y∈e.target) ∧
      ∀x∈e.source,μ' (e x)=μ x ∧
        Form.pullback (E:=E) (F:=E') (e:M→M') Ω'.form x=Ω.form x := by
  have hEqual : actualOriginalActiveFaceMoment μ' q=actualOriginalActiveFaceMoment μ p := by
    unfold actualOriginalActiveFaceMoment
    rw [←hSame]
  have hAct' (i:I) : actualOriginalActiveFaceMoment μ' q (ν (idx i))=bound (idx i) := by
    rw [hEqual]
    exact hAct i
  have hCover' (f:F₀) (hf:f∈rows) (hg:actualOriginalActiveFaceMoment μ' q (ν f)=bound f) :
      f∈range idx :=
    hCover f hf (by rwa [hEqual] at hg)
  obtain ⟨Y',_χ',A',_hMark',hBase',_hOrb',_hInv'⟩ :=
    exists_actualOriginalLiteralBookRawTube ψ' q C₁ χ₁ hMark₁ Ω' μ' hψ' hμ' hEff' hToric'
      hCv' hConn' ν bound rows idx B R hR hImage' hIdx hRow hAct' hCover'
  have hVal : μ p=μ' (A'.chart (1,0)) :=
    hSame.trans (congrArg μ' hBase').symm
  have hCC : IsPreconnected (μ' ⁻¹' ({μ' (A'.chart (1,0))}:Set D★)) := by
    rw [hBase']
    exact hConn'
  exact exists_actualOriginalToSameBookMarkSaturatedComparison ψ p C₀ χ₀ hMark₀
    Ω μ hψ hμ hEff hToric hCv hConn ν bound rows idx B R hR hImage hIdx hRow hAct hCover
    ψ' Ω' μ' hψ' hμ' A' hVal hCC

#print axioms exists_actualOriginalToSameBookMarkSaturatedComparison
#print axioms exists_actualTwoOriginalsSameBookMarkSaturatedComparison
end CannasHarness.Chapter28ActualOriginalSameBookMarkComparison
