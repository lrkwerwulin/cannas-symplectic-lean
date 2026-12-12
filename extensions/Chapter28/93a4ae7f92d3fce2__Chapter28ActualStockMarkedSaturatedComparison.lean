import CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint
import CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
import CannasHarness.Chapter28ActualNativeTwoSidedMomentSaturation
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Chapter28ActualStockAffineChartCenterOrbit
open CannasHarness.Chapter28ActualNativeTwoSidedMomentSaturation
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockMarkedComparisonFlow
open CannasHarness.Chapter28ActualMoserCylinderNativeChart
open CannasHarness.Chapter28ActualNativeMoserPencilTransport
open CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
open CannasHarness.Chapter28ActualMarkedSupportedMoserField
open CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
open CannasHarness.Chapter28ActualNativeFlowFirstIntegral
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualBookFullGroupBasicComparison
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Chapter28ActualTransverseComparisonForm
open CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
open CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier
open CannasHarness.Chapter28ActualStockInvariantTransverseBalls
open CannasHarness.Chapter28ActualStockRadialOpenTime
open CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral
open CannasHarness.Chapter28ActualNativeRadialPrimitiveBasic
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal

open CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualOriginalMoserFieldOnWindow
open CannasHarness.Chapter28ActualOriginalMoserNativeSection

variable {I J N K M M' E F S Y Y' : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ,F) ∞ M']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Z" => (Y×S)
local notation "X" => (L×Z)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "Iₓ" => 𝓘(ℝ,D×Z)
local notation "I𝕥" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) I₀)
local instance stockMarkedPrimitiveAmbientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockMarkedPrimitiveAngularAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMarkedPrimitiveAngularLie : LieGroup 𝓘(ℝ,D) ∞ L := standardCircleProductLieGroup J
local instance stockMarkedPrimitiveMixedAtlas : ChartedSpace (D×Z) X := prodChartedSpace D L Z Z

open CannasHarness.Chapter28ActualMarkedWholeGroupMoserSeed
open CannasHarness.Chapter28ActualMarkedSpacetimeRectangle
open CannasHarness.Chapter28ActualMarkedQuadraticCutoff
open CannasHarness.Chapter28ActualMarkedNativeCutoff
open CannasHarness.Chapter28ActualMarkedCompactMoserExtension
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
local notation "I_unit" => (Icc (0:ℝ) 1)
/-- Actual saturated local comparison at the common center level
of the two genuine marked affine charts on compact manifolds.
Both true attained center fibers exhaust their marked whole orbits
by preconnectedness; the actual time-one comparison is then
restricted to a single literal open moment window on both sides. -/
theorem exists_actualStockMarkedSaturatedComparison
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ) (hγ:γ≠0)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ₀ μ₀)
    (C₁:ActualStockMixedAffineChart Y' B R H ρ Ψ κ γ ψ₁ μ₁)
    [T2Space M] [T2Space M'] [CompactSpace M] [CompactSpace M']
    (hCenter:μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0)))
    (hConn₀:IsPreconnected (μ₀ ⁻¹' ({μ₀ (C₀.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ))))
    (hConn₁:IsPreconnected (μ₁ ⁻¹' ({μ₁ (C₁.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ)))) :
    ∃ O:Set (Dɢ→L[ℝ]ℝ),∃Dsat:PartialDiffeomorph I₀ I₁ M M' ∞,
      IsOpen O ∧ μ₀ (C₀.nativeChart (1,0,0))∈O ∧ Dsat.source=μ₀ ⁻¹' O ∧ Dsat.target=μ₁ ⁻¹' O ∧
      (∀g:G,∀p∈Dsat.source,ψ₀.action g p∈Dsat.source ∧ Dsat (ψ₀.action g p)=ψ₁.action g (Dsat p)) ∧
      (∀g:G,∀y∈Dsat.target,ψ₁.action g y∈Dsat.target) ∧
      ∀p∈Dsat.source,μ₁ (Dsat p)=μ₀ p ∧
        Form.pullback (E:=E) (F:=F) (Dsat:M→M') η₁.form p=η₀.form p := by
  let p₀ := C₀.nativeChart (1,0,0)
  let p₁ := C₁.nativeChart (1,0,0)
  let q := μ₀ p₀
  obtain ⟨_,Dend,hZD,_,hDE,hDT,hDM,hDΩ⟩ :=
    exists_actualStockMarkedNativeMoserEndpoint ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
      H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  have hp₀ : p₀∈Dend.source := hZD ⟨1,rfl⟩
  have hWhole₀ := actualStockAffineChart_wholeCenterFiber ψ₀ η₀ μ₀ hμ₀
    H χ ρ Ψ κ B R hR hMark γ hγ hPhase C₀ hConn₀
  have hWhole₁ := actualStockAffineChart_wholeCenterFiber ψ₁ η₁ μ₁ hμ₁
    H χ ρ Ψ κ B R hR hMark γ hγ hPhase C₁ hConn₁
  have hOrbit₁ : μ₁ ⁻¹' ({q}:Set (Dɢ→L[ℝ]ℝ))=ψ₁.orbit p₁ := by
    change μ₁ ⁻¹' ({μ₀ p₀}:Set (Dɢ→L[ℝ]ℝ))=_
    have hc : μ₀ p₀=μ₁ p₁ := hCenter
    rw [hc]
    exact hWhole₁.trans (actualStockAffineChart_center_eq_fullOrbit ψ₁ μ₁ H χ ρ Ψ κ B R hR hMark γ C₁)
  have hD0 : Dend p₀∈Dend.target := Dend.map_source hp₀
  have hD1 : Dend p₀∈μ₁ ⁻¹' ({q}:Set (Dɢ→L[ℝ]ℝ)) := mem_singleton_iff.mpr (hDM p₀ hp₀)
  have hD1' : Dend p₀∈ψ₁.orbit p₁ := hOrbit₁ ▸ hD1
  obtain ⟨g,hg⟩ := hD1'
  have hp₁ : p₁∈Dend.target := by
    have h := hDT g⁻¹ (Dend p₀) hD0
    rw [←hg,←ψ₁.mul,inv_mul_cancel,ψ₁.one] at h
    exact h
  have hS0 : μ₀ ⁻¹' ({q}:Set (Dɢ→L[ℝ]ℝ))⊆Dend.source := by
    change μ₀ ⁻¹' ({μ₀ p₀}:Set (Dɢ→L[ℝ]ℝ))⊆Dend.source
    rw [hWhole₀]
    exact hZD
  have hS1 : μ₁ ⁻¹' ({q}:Set (Dɢ→L[ℝ]ℝ))⊆Dend.target := by
    rw [hOrbit₁]
    rintro _ ⟨a,rfl⟩
    exact hDT a p₁ hp₁
  obtain ⟨O,Dsat,hO,hq,hSrc,hTgt,_,_,he,hF,hMG⟩ :=
    exists_actualNativeTwoSidedMomentSaturation μ₀ μ₁ hμ₀.smooth.continuous hμ₁.smooth.continuous q
      Dend hS0 hS1 hDM η₀.form η₁.form hDΩ ψ₀.action ψ₁.action
      (actualOriginalMoment_invariant_of_abelian ψ₀ η₀ μ₀ hμ₀)
      (actualOriginalMoment_invariant_of_abelian ψ₁ η₁ μ₁ hμ₁)
      (fun a p hp↦(hDE a p hp).2)
  exact ⟨O,Dsat,hO,hq,hSrc,hTgt,he,hF,hMG⟩

#print axioms exists_actualStockMarkedSaturatedComparison
end CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
