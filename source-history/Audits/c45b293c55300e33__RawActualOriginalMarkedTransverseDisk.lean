import CannasHarness.Chapter28ActualOriginalRawSignedTubeFromDisk

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalMarkedTransverseDisk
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
open CannasHarness.Chapter28ActualOriginalRawSignedTubeFromDisk
open CannasHarness.Chapter28ActualAmbientStockOpenDiskTube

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

theorem raw_original_local_markedDisk_gives_full_signed_orbit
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
    ∃ (t:I→Bool)
      (P:ActualRawMarkedStockTube (Y:=Y) (actualRawSignedIntegralBasis t B) (actualRawSignedRealBasis t R) ψ η),
      P.chart (1,0)=p ∧ range (fun l:L↦P.chart (l,0))=ψ.orbit p ∧ ψ.orbit p⊆P.chart.target := by
  obtain ⟨_,_,t,P,_,_,_,_,_,hc,ho⟩ :=
    exists_actualOriginalRawSignedTube_from_markedDisk ψ η μ hη hμ hDim p B R hR χ hMark
      r hr s hS hCenter hEquiv hA hD hComp
  refine ⟨t,P,?_,ho,?_⟩
  · have he := hc 1
    rwa [map_one,ψ.one] at he
  · intro q hq
    obtain ⟨l,rfl⟩ := ho.symm ▸ hq
    exact P.chart.map_source (P.axis l)

local instance literalRawRealPairAtlas : ChartedSpace (ℝ×ℝ) (ℝ×ℝ) :=
  prodChartedSpace ℝ ℝ ℝ ℝ

/-- Independent concrete proper open-disk example, with unchanged
native map on the new ambient uniform product. -/
theorem raw_actual_proper_open_real_disk_to_ambient :
    ∃ (δ:ℝ) (e:PartialDiffeomorph (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ×ℝ)
        (ℝ×ℝ) (ℝ×ℝ) ∞),
      0<δ ∧ e.source=univ×ˢMetric.ball (0:ℝ) δ ∧ ∀x∈e.source,e x=x := by
  let U : Opens ℝ := ⟨Metric.ball 0 1,Metric.isOpen_ball⟩
  let z : U := ⟨0,Metric.mem_ball_self zero_lt_one⟩
  let j₀ := actualOpenDiskProductInclusion («D»:=ℝ) («L»:=ℝ) U z
  have hC : j₀.source=univ×ˢ(univ:Set U) := by
    change (univ:Set (ℝ×U))=univ×ˢ(univ:Set U)
    exact univ_prod_univ.symm
  let j₁ : PartialDiffeomorph (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ×ℝ)
      (ℝ×U) (ℝ×ℝ) ∞ :=
    { toPartialEquiv := j₀.toPartialEquiv
      open_source := j₀.open_source
      open_target := j₀.open_target
      contMDiffOn_toFun := by rw [modelWithCornersSelf_prod]; exact j₀.contMDiffOn_toFun
      contMDiffOn_invFun := by rw [modelWithCornersSelf_prod]; exact j₀.contMDiffOn_invFun }
  obtain ⟨δ,e,hδ,hE,hV⟩ := exists_actualAmbientStockUniformDiskTube U z rfl univ
    isOpen_univ (mem_univ _) j₁ hC
  refine ⟨δ,e,hδ,hE,?_⟩
  intro x hx
  obtain ⟨y,hy,_,he⟩ := hV x hx
  have hv : j₁ (x.1,y)=x := Prod.ext rfl hy
  exact he.trans hv

#print axioms raw_original_local_markedDisk_gives_full_signed_orbit
#print axioms raw_actual_proper_open_real_disk_to_ambient
end CannasHarness.RawActualOriginalMarkedTransverseDisk
