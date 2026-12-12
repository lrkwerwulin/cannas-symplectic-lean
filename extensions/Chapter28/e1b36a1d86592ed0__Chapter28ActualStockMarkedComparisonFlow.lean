import CannasHarness.Chapter28ActualMarkedSupportedMoserField
import CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
import CannasHarness.Chapter28ActualNativeFlowFirstIntegral

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockMarkedComparisonFlow
open CannasHarness.Smooth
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
/-- Actual integration of the exact stock-marked comparison field.
The path stays in one physical carrier on the entire closed unit
interval, fixes the entire original center, commutes with the full
stock torus, and preserves the original moment itself. The form
transport is a separate geometric result, not assumed or asserted. -/
theorem exists_actualStockMarkedComparisonFlow
    (ψ₀:SmoothAction Dɢ G E M) (η₀:SymplecticForm E M) (μ₀:M→Dɢ→L[ℝ]ℝ)
    (hη₀:ψ₀.IsSymplectic η₀) (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction Dɢ G F M') (η₁:SymplecticForm F M') (μ₁:M'→Dɢ→L[ℝ]ℝ)
    (hη₁:ψ₁.IsSymplectic η₁) (hμ₁:IsMomentMap ψ₁ η₁ μ₁)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ₀ μ₀)
    (C₁:ActualStockMixedAffineChart Y' B R H ρ Ψ κ γ ψ₁ μ₁)
    [T2Space M]
    (hCenter:μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0))) :
    ∃ C:PartialDiffeomorph I₀ I₁ M M' ∞,∃O V U:Set M,∃α:Form E M 1,∃cut:ℝ→M→E,∃θ:Isotopy E M,
      let Z₀ := Set.range (fun l:L↦C₀.nativeChart (l,0))
      let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
      let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
      let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
      let vel : ℝ→M→E := actualNativeMoserInverseField P α
      IsCompact Z₀ ∧ IsOpen O ∧ IsOpen V ∧ IsOpen U ∧ Z₀⊆U ∧ U⊆V ∧ V⊆O∩C.source ∧
      (∀g:G,∀p∈V,ψ₀.action g p∈V) ∧ (∀g:G,∀p∈U,ψ₀.action g p∈U) ∧ I_unit×ˢV⊆Ω ∧
      (∀p∈C.source,μ₁ (C p)=μ₀ p) ∧
      (∀g:G,∀p∈C.source,ψ₀.action g p∈C.source ∧ C (ψ₀.action g p)=ψ₁.action g (C p)) ∧
      (∀p∈Z₀,Form.pullback (C:M→M') η₁.form p=η₀.form p) ∧
      (∀p∈O,Form.exteriorDerivative α p=Δ p) ∧
      ContMDiff I𝕥 (I𝕥).tangent ∞
        (fun z:ℝ×M↦(⟨z,((0:ℝ),cut z.1 z.2)⟩:TangentBundle I𝕥 (ℝ×M))) ∧
      (∀t∈I_unit,∀p∈V,cut t p=vel t p) ∧
      (∀p∈Z₀,∀t:ℝ,θ.atTime t p=p) ∧
      (∀t∈I_unit,∀g:G,∀p:M,θ.atTime t (ψ₀.action g p)=ψ₀.action g (θ.atTime t p)) ∧
      (∀p∈U,∀t∈I_unit,θ.atTime t p∈V ∧
        (mfderiv IR I₀ (fun s:ℝ↦θ.atTime s p) t:ℝ→L[ℝ]E) (1:ℝ)=vel t (θ.atTime t p)) ∧
      (∀p∈U,∀t∈I_unit,μ₀ (θ.atTime t p)=μ₀ p ∧ μ₁ (C (θ.atTime t p))=μ₀ p) ∧
      (∀z∈Ω,∀v:E,Form.eval₂ (P z.1) z.2 (vel z.1 z.2) v= -Form.eval₁ α z.2 v) ∧
      ∀z∈Ω,Form.exteriorDerivative (P z.1) z.2=0 ∧
        HasDerivAt (fun t:ℝ↦(show E [⋀^Fin 2]→L[ℝ]ℝ from P t z.2))
          (Form.exteriorDerivative α z.2) z.1 := by
  obtain ⟨C,O,V,K₀,α,cut,hZK,hO,hV,hZV,hK,hVI,hStrip,hCμ,hCeq,hCtr,hDα,
    hZ,hSp,hTm,hFix,hLoc,hEq,hContr,hTang,hTime⟩ :=
    exists_actualMarkedSupportedMoserField ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
      H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  let Z₀ := Set.range (fun l:L↦C₀.nativeChart (l,0))
  let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
  let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
  let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
  let vel : ℝ→M→E := actualNativeMoserInverseField P α
  have hSmooth (g:G) : ContMDiff I₀ I₀ ∞ (ψ₀.action g) :=
    ψ₀.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨θ,U,hU,hZU,hUV,hUI,hFixed,hθEq,_,hSta⟩ :=
    exists_actualSupportedEquivariantIsotopy cut vel hZ K₀ hK hSp hTm ψ₀.action hSmooth
      hEq Z₀ V hV hZV hVI hFix hLoc
  have hVOpen : V⊆O∩C.source := by
    intro p hp
    have hh : ((0:ℝ),p)∈Ω := hStrip ⟨⟨le_rfl,zero_le_one⟩,hp⟩
    exact ⟨hh.2,hh.1.1⟩
  have hI : I_unit⊆Ioo (-1:ℝ) 2 := by
    rintro t ⟨hl,hr⟩
    exact ⟨lt_of_lt_of_le (by norm_num) hl,lt_of_le_of_lt hr (by norm_num)⟩
  refine ⟨C,O,V,U,α,cut,θ,hZK,hO,hV,hU,hZU,hUV,hVOpen,hVI,hUI,hStrip,
    hCμ,hCeq,hCtr,hDα,hZ,hLoc,hFixed,(fun t ht↦hθEq t (hI ht)),hSta,?_,hContr,hTime⟩
  intro p hp t ht
  have hPath : ContMDiff IR I₀ ∞ (fun s:ℝ↦θ.atTime s p) :=
    θ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hh : μ₀ (θ.atTime t p)=μ₀ p := by
    apply ContinuousLinearMap.ext
    intro v
    let φ : M→ℝ := fun x↦μ₀ x v
    let ev : (Dɢ→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hφ : ContMDiff I₀ IR ∞ φ := ev.contDiff.contMDiff.comp hμ₀.smooth
    have h₁ (s:ℝ) (hs:s∈I_unit) :
        (mfderiv I₀ IR φ (θ.atTime s p):E→L[ℝ]ℝ) (vel s (θ.atTime s p))=0 :=
      hTang (s,θ.atTime s p) (hStrip ⟨hs,(hSta p hp s hs).1⟩) v
    have he := actualNativeFirstIntegral_preserved (fun s:ℝ↦θ.atTime s p) hPath φ hφ vel
      (fun s hs↦(hSta p hp s hs).2) h₁ t ht
    rwa [θ.starts] at he
  exact ⟨hh,(hCμ _ (hVOpen (hSta p hp t ht).1).2).trans hh⟩

#print axioms exists_actualStockMarkedComparisonFlow
end CannasHarness.Chapter28ActualStockMarkedComparisonFlow
