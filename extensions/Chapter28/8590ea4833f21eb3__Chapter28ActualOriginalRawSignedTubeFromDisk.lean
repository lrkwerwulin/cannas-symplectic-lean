import CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
import CannasHarness.Chapter28ActualOriginalRawSignedTubeFromOrdinary
import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalRawSignedTubeFromDisk
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualRawSignedFrameFlip
open CannasHarness.Chapter28ActualRawSignedNativeFiber
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualOriginalRawSignedTubeFromOrdinary

variable {I J N Y E M:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "F" => (Y×(I→ℂ))
local notation "X" => (L×F)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᵗ" => 𝓘(ℝ,F)
local notation "Iₓ" => 𝓘(ℝ,D×F)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockFullAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockFreeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockProductAtlas : ChartedSpace (D×F) X := prodChartedSpace D L F F

/-- A genuine marked local equivariant smooth disk and its
complementary native first jets supply the actual signed raw stock
tube. The construction uses the native inverse theorem, an actual
uniform ambient disk, and a physical marked sign correction. The
image retains the entire original orbit, not just its base point.
The marked disk and tangent transversality remain stated hypotheses. -/
theorem exists_actualOriginalRawSignedTube_from_markedDisk
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hη:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ) (hDim:finrank ℝ E=2*Fintype.card N)
    (p:M) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (χ:ψ.stabilizer p≃*C)
    (hMark:∀c:C,(χ.symm c).val=integerTorusHom (fun n i↦B (Sum.inl i) n) c)
    (r:ℝ) (hr:0<r) (s:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r→M)
    (hS:ContMDiff Iᵗ Iₘ ∞ s) (hCenter:s (actualOriginalStockOpenTransverseDisk_center r hr)=p)
    (hEquiv:∀(c:C)(x:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r),
      s (actualOriginalStockOpenTransverseDisk_rotate r c x)=
        ψ.action (integerTorusHom (fun n i↦B (Sum.inl i) n) c) (s x))
    (hA:Injective (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E))
    (hD:Injective (mfderiv Iᵗ Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr):F→L[ℝ]E))
    (hComp:IsCompl
      ((mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E).toLinearMap.range)
      ((mfderiv Iᵗ Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr):F→L[ℝ]E).toLinearMap.range)) :
    ∃ (δ:ℝ) (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (t:I→Bool)
      (P:ActualRawMarkedStockTube (Y:=Y) (actualRawSignedIntegralBasis t B) (actualRawSignedRealBasis t R) ψ η),
    let B₁ := actualRawSignedIntegralBasis t B
    let R₁ := actualRawSignedRealBasis t R
    let χ₁ := χ.trans (actualRawSignedPhaseFlip t)
    0<δ ∧ e.source=univ×ˢMetric.ball (0:F) δ ∧ P.chart.target=e.target ∧
      (∀k:I⊕J,realIntegerLatticePoint (B₁ k)=R₁ k) ∧
      (∀c:C,(χ₁.symm c).val=integerTorusHom (fun n i↦B₁ (Sum.inl i) n) c) ∧
      (∀l:L,P.chart (l,0)=ψ.action (actualBookStockFreeMonomial B l) p) ∧
      range (fun l:L↦P.chart (l,0))=ψ.orbit p := by
  obtain ⟨δ,e,hδ,hSrc,hAxis,hAct⟩ :=
    exists_actualOriginalStockWholeOrbitChart_from_markedDisk ψ p B χ hMark r hr s hS hCenter hEquiv
      hA hD hComp
  obtain ⟨t,P,hR₁,hMk₁,hT,hZ⟩ :=
    exists_actualOriginalRawSignedTube_from_ordinary ψ η μ hη hμ hDim B R hR (ψ.stabilizer p) χ hMark
      e (fun l↦(hAxis l).1) hAct
  have hp (l:L) : P.chart (l,0)=ψ.action (actualBookStockFreeMonomial B l) p :=
    (hZ l).trans (hAxis l).2
  refine ⟨δ,e,t,P,hδ,hSrc,hT,hR₁,hMk₁,hp,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨l,rfl⟩
    exact ⟨actualBookStockFreeMonomial B l,(hp l).symm⟩
  · rintro _ ⟨g,rfl⟩
    have hMap (a:C) : (χ.symm (fun k↦a ((Equiv.refl I).symm k))).val=
        integerTorusHom (fun n i↦B (Sum.inl i) n) a := hMark a
    obtain ⟨l,h,hh⟩ := actualBookFullAmbientFactorization B R hR (ψ.stabilizer p) χ (Equiv.refl I) hMap g
    have hhfix : ψ.action h.val p=p := h.property
    refine ⟨l,?_⟩
    change P.chart (l,0)=ψ.action g p
    rw [hp,←hh,ψ.mul,hhfix]

#print axioms exists_actualOriginalRawSignedTube_from_markedDisk
end CannasHarness.Chapter28ActualOriginalRawSignedTubeFromDisk
