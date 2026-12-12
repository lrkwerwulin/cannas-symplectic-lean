import CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
import CannasHarness.Chapter28ActualStockAffineChartReweight
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockMatchedViaReweight
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockMarkedSaturatedComparison
open CannasHarness.Chapter28ActualStockAffineChartReweight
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

variable {I J N K M M' E F S S' Y Y' : Type} [Fintype J] [Fintype N] [Fintype I] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup S'] [NormedSpace ℝ S']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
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
/-- Original marked local comparison with different actual slice
models and different positive weights. No common native slice
carrier, common scale, or equality of the free coordinate charts is
assumed: the matching is constructed by the true full-H phase and
literal positive scale. Moment-saturation still requires the
actual attained center fibers to be preconnected. -/
theorem exists_actualStockMarkedSaturatedComparison_reweight
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (H:Subgroup G) (χ:H≃*(K→Circle))
    (ρ:H→*(S≃L[ℝ]S)) (ρ':H→*(S'≃L[ℝ]S'))
    (Ψ:S≃L[ℝ](K→ℂ)) (Ψ':S'≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (a b:ℝ) (ha:0<a) (hb:0<b)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀r:I→Circle,(χ.symm (fun k↦r (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) r)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (hPhase':∀(h:H)(w:S')(i:K),Ψ' (ρ' h w) i=(χ h i:ℂ)*Ψ' w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ a ψ₀ μ₀)
    (C₁:ActualStockMixedAffineChart Y' B R H ρ' Ψ' κ b ψ₁ μ₁)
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
  let f : Y≃L[ℝ]Y' := C₀.coframe.trans C₁.coframe.symm
  obtain ⟨_,C₁',_,_,hAxis,_⟩ := exists_actualStockAffineChart_reweight ψ₁ μ₁ H χ
    ρ ρ' Ψ Ψ' hPhase hPhase' κ B R a b ha hb f C₁
  have hCenter' : μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁'.nativeChart (1,0,0)) := by
    rw [hAxis 1]
    exact hCenter
  have hConn₁' : IsPreconnected (μ₁ ⁻¹' ({μ₁ (C₁'.nativeChart (1,0,0))}:Set (Dɢ→L[ℝ]ℝ))) := by
    rw [hAxis 1]
    exact hConn₁
  letI : FiniteDimensional ℝ Y := FiniteDimensional.of_injective C₀.coframe.toLinearMap C₀.coframe.injective
  exact exists_actualStockMarkedSaturatedComparison ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
    H χ ρ Ψ κ B R a ha.ne' hR hMark hPhase C₀ C₁' hCenter' hConn₀ hConn₁'

#print axioms exists_actualStockMarkedSaturatedComparison_reweight
end CannasHarness.Chapter28ActualStockMatchedViaReweight
