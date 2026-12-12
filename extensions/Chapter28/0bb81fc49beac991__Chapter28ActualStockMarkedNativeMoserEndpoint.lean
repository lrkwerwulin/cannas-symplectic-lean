import CannasHarness.Chapter28ActualStockMarkedComparisonFlow
import CannasHarness.Chapter28ActualNativeMoserPencilTransport
import CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint
open CannasHarness.Smooth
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
/-- True local original-to-comparison equivariant symplectic
diffeomorphism on an invariant open neighborhood of the entire
marked center orbit, developed from the actual integrated field.
The source and target have their original manifolds; both native
moment maps agree after comparison. This is local marked uniqueness
for the supplied pair of genuine mixed affine charts, not global
Delzant gluing or classification. -/
theorem exists_actualStockMarkedNativeMoserEndpoint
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
    ∃ C Dend:PartialDiffeomorph I₀ I₁ M M' ∞,
      let center := Set.range (fun l:L↦C₀.nativeChart (l,0))
      center⊆Dend.source ∧ (∀p∈center,Dend p=C p) ∧
      (∀g:G,∀p∈Dend.source,ψ₀.action g p∈Dend.source ∧ Dend (ψ₀.action g p)=ψ₁.action g (Dend p)) ∧
      (∀g:G,∀q∈Dend.target,ψ₁.action g q∈Dend.target) ∧
      (∀p∈Dend.source,μ₁ (Dend p)=μ₀ p) ∧
      ∀p∈Dend.source,Form.pullback (E:=E) (F:=F) (Dend:M→M') η₁.form p=η₀.form p := by
  obtain ⟨C,_,V,U,α,cut,θ,_,_,hV,hU,hZU,_,hVC,_,hUI,hStrip,_,hCeq,_,_,
    hZer,hLoc,hCenterFix,hEq,hStay,hMoment,hContr,hT⟩ :=
    exists_actualStockMarkedComparisonFlow ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
      H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  let center := Set.range (fun l:L↦C₀.nativeChart (l,0))
  let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
  let vel : ℝ→M→E := actualNativeMoserInverseField P α
  let Φ : ℝ×M→M := fun z↦θ.atTime z.1 z.2
  have hΦ : ContMDiff I𝕥 I₀ ∞ Φ := θ.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)
  obtain ⟨hP0,hP1⟩ := actualNativeComparisonAffinePencil_endpoints C η₀.form η₁.form
  have hNeg (t:ℝ) (ht:t∈I_unit) (q:M) (hq:q∈V) (u:E) :
      Form.eval₂ (P t) q (vel t q) u= -Form.eval₁ α q u :=
    hContr (t,q) (hStrip ⟨ht,hq⟩) u
  have hVTime (t:ℝ) (ht:t∈I_unit) (q:M) (hq:q∈V) :
      Form.exteriorDerivative (P t) q=0 ∧
      HasDerivAt (fun s:ℝ↦(show E [⋀^Fin 2]→L[ℝ]ℝ from P s q))
        (Form.exteriorDerivative α q) t :=
    hT (t,q) (hStrip ⟨ht,hq⟩)
  have hCutF := actualZeroClock_fixedTimeSpatialSection cut hZer 0
  have h0 : (0:ℝ)∈I_unit := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ)∈I_unit := ⟨zero_le_one,le_rfl⟩
  have hNeg0 (q:M) (hq:q∈V) (u:E) :
      Form.eval₂ η₀.form q (cut 0 q) u= -Form.eval₁ α q u := by
    have hL : cut 0 q=vel 0 q := hLoc 0 h0 q hq
    have hPZ : P 0=η₀.form := hP0
    rw [hL,←hPZ]
    exact hNeg 0 h0 q hq u
  have hα := actualNativeComparisonPrimitive_smoothAt η₀.form η₀.isSymplectic.1 α (cut 0) hCutF V hV hNeg0
  have hCoeff (p:M) (t:ℝ) (x:E)
      (hx:x∈(chartAt E p).target) (hVx:(chartAt E p).symm x∈V) :
      ContDiffAt ℝ ∞ (fun z:ℝ×E↦Form.inChart (P z.1) p z.2) (t,x) := by
    let Kp := actualNativeCoefficientDomain (E:=E) C.source p
    have hOpen : IsOpen ((univ:Set ℝ)×ˢKp) :=
      isOpen_univ.prod (actualNativeCoefficientDomain_open C.source C.open_source p)
    have hAt : (t,x)∈(univ:Set ℝ)×ˢKp := ⟨mem_univ _,hx,(hVC hVx).2⟩
    have hh := actualNativeComparisonAffinePencil_jointSmooth C η₀.form η₁.form
      η₀.isSymplectic.1 η₁.isSymplectic.1 p
    exact (hh (t,x) hAt).contDiffAt (hOpen.mem_nhds hAt)
  have hTensor (a:M) (ha:a∈U) :
      Form.pullback (E:=E) (F:=E) (θ.atTime 1:M→M) (Form.pullback (E:=E) (F:=F) (C:M→M') η₁.form) a=η₀.form a := by
    have hh := actualNativeMoserPencil_pullback_constant P α Φ hΦ U V hU vel hCoeff hα hStay hNeg hVTime a ha 1 h1
    change Form.pullback (E:=E) (F:=E) (θ.atTime 1:M→M)
      (actualNativeComparisonAffinePencil C η₀.form η₁.form 1) a=
      Form.pullback (E:=E) (F:=E) (fun p:M↦θ.atTime 0 p)
        (actualNativeComparisonAffinePencil C η₀.form η₁.form 0) a at hh
    have hh0 : (fun p:M↦θ.atTime 0 p)=id := funext θ.starts
    rw [hP1,hP0,hh0] at hh
    exact hh.trans (actualNativePullback_id 2 η₀.form a)
  have hTgt (p:M) (hp:p∈U) : θ.atTime 1 p∈C.source :=
    (hVC (hStay p hp 1 h1).1).2
  have hEq' (g:G) (p:M) (hp:p∈U) :
      C (θ.atTime 1 (ψ₀.action g p))=ψ₁.action g (C (θ.atTime 1 p)) := by
    rw [hEq 1 h1 g p]
    exact (hCeq g _ (hTgt p hp)).2
  obtain ⟨Dend,_,hZD,hZMap,hDE,hDT,hDM,hDΩ⟩ := exists_actualMarkedMoserEndpoint C (θ.atTime 1)
    η₀.form η₁.form U center hU hZU hTgt (fun p hp↦hCenterFix p hp 1)
    ψ₀.action ψ₁.action μ₀ μ₁ hUI hEq' (fun p hp↦(hMoment p hp 1 h1).2) hTensor
  exact ⟨C,Dend,hZD,hZMap,hDE,hDT,hDM,hDΩ⟩

#print axioms exists_actualStockMarkedNativeMoserEndpoint
end CannasHarness.Chapter28ActualStockMarkedNativeMoserEndpoint
