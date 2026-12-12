import CannasHarness.Chapter28ActualMarkedCompactMoserExtension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedSupportedMoserField
open CannasHarness.Smooth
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
/-- Actual supported native zero-clock Moser field constructed
from the same true original stock marked comparison and primitive.
The compact support and invariant open initial carrier are
constructed around the genuine matching compact center orbit.
This is the field ready for integration, not a supplied flow. -/
theorem exists_actualMarkedSupportedMoserField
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
    ∃ C:PartialDiffeomorph I₀ I₁ M M' ∞,∃O V K₀:Set M,∃α:Form E M 1,∃cut:ℝ→M→E,
      let e := C₀.nativeChart
      let Z₀ := Set.range (fun l:L↦e (l,0))
      let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
      let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
      let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
      let vel : ℝ→M→E := actualNativeMoserInverseField P α
      IsCompact Z₀ ∧ IsOpen O ∧ IsOpen V ∧ Z₀⊆V ∧ IsCompact K₀ ∧
      (∀g:G,∀p∈V,ψ₀.action g p∈V) ∧ I_unit×ˢV⊆Ω ∧
      (∀p∈C.source,μ₁ (C p)=μ₀ p) ∧
      (∀g:G,∀p∈C.source,ψ₀.action g p∈C.source ∧ C (ψ₀.action g p)=ψ₁.action g (C p)) ∧
      (∀p∈Z₀,Form.pullback (C:M→M') η₁.form p=η₀.form p) ∧
      (∀p∈O,Form.exteriorDerivative α p=Δ p) ∧
      ContMDiff I𝕥 (I𝕥).tangent ∞
        (fun z:ℝ×M↦(⟨z,((0:ℝ),cut z.1 z.2)⟩:TangentBundle I𝕥 (ℝ×M))) ∧
      (∀p∉K₀,∀t:ℝ,cut t p=0) ∧ (∀t∉Icc (-2:ℝ) 3,∀p:M,cut t p=0) ∧
      (∀p∈Z₀,∀t:ℝ,cut t p=0) ∧ (∀t∈I_unit,∀p∈V,cut t p=vel t p) ∧
      (∀g:G,∀t:ℝ,∀p:M,cut t (ψ₀.action g p)=(mfderiv I₀ I₀ (ψ₀.action g) p:E→L[ℝ]E) (cut t p)) ∧
      (∀z∈Ω,∀v:E,Form.eval₂ (P z.1) z.2 (vel z.1 z.2) v= -Form.eval₁ α z.2 v) ∧
      (∀z∈Ω,∀v:Dɢ,(mfderiv I₀ 𝓘(ℝ,ℝ) (fun p:M↦μ₀ p v) z.2:E→L[ℝ]ℝ) (vel z.1 z.2)=0) ∧
      ∀z∈Ω,Form.exteriorDerivative (P z.1) z.2=0 ∧
        HasDerivAt (fun t:ℝ↦(show E [⋀^Fin 2]→L[ℝ]ℝ from P t z.2)) (Form.exteriorDerivative α z.2) z.1 := by
  obtain ⟨C,O,U₀,α,hZK,hO,hZO,hOC,hM,hC,hInvO,hCenter₀,hD,hAi,hAh,
    hU₀,hZU,hUO,hAct,hΩ,hStrip,hX0,hX,hContr,hXi,hTang,hDTime⟩ :=
    exists_actualMarkedWholeGroupMoserSeed ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁
      H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  let e := C₀.nativeChart
  let q := actualMarkedChartTransverseReadout e
  let Z₀ := Set.range (fun l:L↦e (l,0))
  let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
  let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
  let vel : ℝ→M→E := actualNativeMoserInverseField P α
  have hAxis (t:ℝ) (ht:t∈I_unit) (l:L) : (t,e (l,0))∈Ω := hStrip ⟨ht,hZU ⟨l,rfl⟩⟩
  obtain ⟨ε,hε,hε₁,U,hU,h0,hRect⟩ := exists_actualMarkedSpacetimeRectangle e Ω hΩ C₀.axis hAxis
  obtain ⟨time,Kt,hTime,hKtC,hKt,hKtU,hKtLong,hTime1,hTime0⟩ := exists_actualMarkedTimeCutoff ε hε hε₁
  obtain ⟨b,V₀,K,hb,hV₀,hV0,hK,hKc,hVK,hKU,hSupport,hB1,_,hPhaseB⟩ :=
    exists_actualMarkedQuadraticCutoff C₀.coframe Ψ ρ χ hPhase U hU h0
  have hSrc (l:L) (y:Z) (hy:y∈K) : (l,y)∈e.source :=
    (hRect (0:ℝ) ⟨neg_nonpos.mpr hε.le,by positivity⟩ l y (hKU hy)).1
  have hB0 (y:Z) (hy:y∉K) : b y=0 := by
    by_contra hn
    exact hy (hSupport (subset_closure (show y∈Function.support b from hn)))
  obtain ⟨sp,hKx,hKxT,hSp,hSpIn,hSpOff,hSp1⟩ :=
    exists_actualMarkedNativeCutoff e b K V₀ hK hVK hSrc hb hB1 hB0
  let Kx := e '' ((univ:Set L)×ˢK)
  let V := e.target ∩ q ⁻¹' V₀
  let cut : ℝ→M→E := fun t p↦(time t*sp p) • vel t p
  have hV : IsOpen V := (actualMarkedChartTransverseReadout_smooth e).continuousOn.isOpen_inter_preimage e.open_target hV₀
  have hZV : Z₀⊆V := by
    rintro p ⟨l,rfl⟩
    have hs := e.map_source (C₀.axis l)
    have hq : q (e (l,0))=0 := congrArg (@Prod.snd L Z) (e.left_inv (C₀.axis l))
    exact ⟨hs,by change q (e (l,0))∈V₀; rw [hq]; exact hV0⟩
  have hCutAct (g:G) (p:M) (hp:p∈e.target) :
      ∃h:H, ψ₀.action g p∈e.target ∧ q (ψ₀.action g p)=((q p).1,ρ h (q p).2) := by
    obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    let x := e.symm p
    let w := (l*x.1,x.2.1,ρ h x.2.2)
    have hW : w∈e.source := C₀.stable l h x (e.symm.map_source hp)
    have hEq : e w=ψ₀.action g p := by
      rw [←hg]
      exact (C₀.equivariant l h x (e.symm.map_source hp)).trans
        (congrArg (ψ₀.action (actualBookStockFreeMonomial B l*h.val)) (e.right_inv hp))
    rw [←hEq]
    exact ⟨h,e.map_source hW,congrArg (@Prod.snd L Z) (e.left_inv hW)⟩
  have hVI (g:G) (p:M) (hp:p∈V) : ψ₀.action g p∈V := by
    obtain ⟨h,hpT,hq⟩ := hCutAct g p hp.1
    refine ⟨hpT,?_⟩
    change q (ψ₀.action g p)∈V₀
    rw [hq]
    exact (hPhaseB h (q p)).1.mpr hp.2
  have hSpAll (g:G) (p:M) : sp (ψ₀.action g p)=sp p := by
    by_cases hp:p∈e.target
    · obtain ⟨h,hpT,hq⟩ := hCutAct g p hp
      rw [hSpIn _ hpT,hSpIn _ hp]
      have he : q (ψ₀.action g p)=((q p).1,ρ h (q p).2) := hq
      change b (q (ψ₀.action g p))=b (q p)
      rw [he]
      exact (hPhaseB h (q p)).2.2
    · have hnp : ψ₀.action g p∉e.target := by
        intro hpg
        obtain ⟨_,hv,_⟩ := hCutAct g⁻¹ (ψ₀.action g p) hpg
        rw [←ψ₀.mul,inv_mul_cancel,ψ₀.one] at hv
        exact hp hv
      rw [hSpOff _ (fun h↦hnp (hKxT h)),hSpOff _ (fun h↦hp (hKxT h))]
  have hSp1V (p:M) (hp:p∈V) : sp p=1 := by
    have h := hSp1 (e.symm p).1 (e.symm p).2 hp.2
    rw [Prod.mk.eta] at h
    exact (congrArg sp (e.right_inv hp.1)).symm.trans h
  have hFit : Kt×ˢKx⊆Ω := by
    intro z hz
    obtain ⟨w,hw,he⟩ := hz.2
    have hT := hRect z.1 ⟨(hKtU hz.1).1.le,(hKtU hz.1).2.le⟩ w.1 w.2 (hKU hw.2)
    have hPair : (z.1,e w)∈Ω := hT.2
    rwa [he,Prod.mk.eta] at hPair
  have hVO : I_unit×ˢV⊆Ω := by
    intro z hz
    let w := e.symm z.2
    have hT := hRect z.1 ⟨(neg_nonpos.mpr hε.le).trans hz.1.1,hz.1.2.trans (le_add_of_nonneg_right hε.le)⟩
      w.1 w.2 (hKU (hVK hz.2.2))
    have he : e (w.1,w.2)=z.2 := e.right_inv hz.2.1
    have hPair : (z.1,e (w.1,w.2))∈Ω := hT.2
    rwa [he,Prod.mk.eta] at hPair
  have hXi' (z:ℝ×M) (hz:z∈Ω) (g:G) : vel z.1 (ψ₀.action g z.2)=
      (mfderiv I₀ I₀ (ψ₀.action g) z.2:E→L[ℝ]E) (vel z.1 z.2) := (hXi z hz g).2
  have hExt := actualMarkedCutoffMoserExtension ψ₀ vel Ω hΩ hX hXi' Z₀ hX0
    time sp hTime hSp Kt Kx V hKt hKx.isClosed hKx hKtLong hFit hTime0 hTime1 hSpOff hSp1V hSpAll
  exact ⟨C,O,V,Kx,α,cut,hZK,hO,hV,hZV,hKx,hVI,hVO,hM,hC,fun p hp↦(hCenter₀ p hp).1,
    hD,hExt.1,hExt.2.2.1,hExt.2.2.2.1,hExt.2.2.2.2.1,hExt.2.2.2.2.2.1,hExt.2.2.2.2.2.2,
    hContr,hTang,hDTime⟩

end CannasHarness.Chapter28ActualMarkedSupportedMoserField
