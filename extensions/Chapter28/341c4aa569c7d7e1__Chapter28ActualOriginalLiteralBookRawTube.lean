import CannasHarness.Chapter28ActualOriginalBookWholeOrbitFullJet
import CannasHarness.Chapter28ActualRawMarkedTubeComparison
import CannasHarness.Chapter28ActualOriginalRawFreePairing

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalLiteralBookRawTube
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
/-- The original raw native symplectic tube in the unchanged
literal book marking: the full original derivative, its positive
complex axes, and its signed free coframe are genuine. No sign flip,
choice of a different facet marking, input chart or assumed local
symplectic equivalence is used. -/
theorem exists_actualOriginalLiteralBookRawTube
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
    (hCover:∀f∈rows,actualOriginalActiveFaceMoment μ p (ν f)=bound f→f∈range idx) :
    ∃(Y:Submodule ℝ E)(χ:ψ.stabilizer p≃*C)
      (A:ActualRawMarkedStockTube (Y:=Y) B R ψ Ω),
      (∀a:C,(χ.symm a).val=actualMarkedActiveDiskMonomial B a) ∧
      A.chart (1,0)=p ∧ range (fun l:L↦A.chart (l,0))=ψ.orbit p ∧
      ∀g:G,∀x∈A.chart.target,ψ.action g x∈A.chart.target := by
  obtain ⟨Y,_T,χ,_r,_hr,_s,δ,e,hMark,hPos,_hFull,_hJet,hδ,hSrc,hBase,hEq,hOrbit,hInv⟩ :=
    exists_actualOriginalLiteralBookWholeOrbitChart_with_positiveNativeJet ψ p C₀ χ₀ hMark₀
      Ω μ hψ hμ hEff hToric hCv hConn ν bound rows idx B R hR hImage hIdx hRow hAct hCover
  let F := Y×(I→ℂ)
  let X := L×F
  let a := actualMarkedActiveDiskMonomial B
  have hAxis (l:L) : ((l,(0:F)):X)∈e.source := by
    rw [hSrc]
    exact ⟨mem_univ _,Metric.mem_ball_self hδ⟩
  have hO (l:L) : e (l,0)=ψ.action (actualBookStockFreeMonomial B l) (e (1,0)) := by
    have hh := (hEq l 1 (1,0) (hAxis 1)).2
    change e (l*(1:L),actualStockTransverseRotation Y 1 (0:F))=
      ψ.action (actualBookStockFreeMonomial B l*a 1) (e (1,0)) at hh
    simpa only [map_zero,map_one,mul_one] using hh
  have hA (c:C) (x:X) (hx:x∈e.source) :
      e (x.1,actualStockTransverseRotation Y c x.2)=ψ.action (a c) (e x) := by
    have hh := (hEq 1 c x hx).2
    change e (1*x.1,actualStockTransverseRotation Y c x.2)=
      ψ.action (actualBookStockFreeMonomial B 1*a c) (e x) at hh
    simpa only [map_one,one_mul] using hh
  obtain ⟨P,hP⟩ := exists_actualOriginalRawSignedFreePairing ψ Ω μ hψ hμ B R hR hToric
    a e (hAxis 1) hO hA
  let A : ActualRawMarkedStockTube (Y:=Y) B R ψ Ω :=
    ⟨e,P,hAxis,hEq,hP,hPos⟩
  exact ⟨Y,χ,A,hMark,hBase,hOrbit,hInv⟩

#print axioms exists_actualOriginalLiteralBookRawTube
end CannasHarness.Chapter28ActualOriginalLiteralBookRawTube
