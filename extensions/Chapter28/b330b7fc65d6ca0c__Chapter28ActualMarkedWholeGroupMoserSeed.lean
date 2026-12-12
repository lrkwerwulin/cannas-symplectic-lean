import CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive
import CannasHarness.Chapter28ActualOriginalMoserNativeSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedWholeGroupMoserSeed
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

/-- Strengthened simultaneous interface: retain the actual
whole-center tensor equality for the very same chosen comparison
and relative primitive, then construct the original signed
native Moser data on a true common neighborhood. This is not
the existence of a flow or a new comparison witness unrelated
to the primitive. -/
theorem exists_actualMarkedWholeGroupMoserSeed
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
    (hCenter:μ₀ (C₀.nativeChart (1,0,0))=μ₁ (C₁.nativeChart (1,0,0))) :
    ∃ C:PartialDiffeomorph I₀ I₁ M M' ∞,∃O W:Set M,∃α:Form E M 1,
      let e := C₀.nativeChart
      let Z₀ := Set.range (fun l:L↦e (l,0))
      let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
      let P := actualNativeComparisonAffinePencil C η₀.form η₁.form
      let Ω := actualNativeComparisonPencilOpenLocus C η₀.form η₁.form ∩ Prod.snd ⁻¹' O
      let vel : ℝ→M→E := actualNativeMoserInverseField P α
      IsCompact Z₀ ∧ IsOpen O ∧ Z₀⊆O ∧ O⊆C.source ∧
      (∀p∈C.source,μ₁ (C p)=μ₀ p) ∧
      (∀g:G,∀p∈C.source,ψ₀.action g p∈C.source ∧ C (ψ₀.action g p)=ψ₁.action g (C p)) ∧
      (∀g:G,∀p∈O,ψ₀.action g p∈O) ∧
      (∀p∈Z₀,Form.pullback (C:M→M') η₁.form p=η₀.form p ∧ α p=0) ∧
      (∀p∈O,Form.exteriorDerivative α p=Δ p) ∧
      (∀g:G,∀p∈O,Form.pullback (ψ₀.action g) α p=α p) ∧
      (∀p∈O,∀u:Dɢ,Form.eval₁ α p (ψ₀.fundamental u p)=0) ∧
      IsOpen W ∧ Z₀⊆W ∧ W⊆O ∧ (∀g:G,∀p∈W,ψ₀.action g p∈W) ∧
      IsOpen Ω ∧ Icc (0:ℝ) 1×ˢW⊆Ω ∧ (∀p∈Z₀,∀t:ℝ,vel t p=0) ∧
      ContMDiffOn I𝕥 (I₀).tangent ∞ (fun z:ℝ×M↦(⟨z.2,vel z.1 z.2⟩:TangentBundle I₀ M)) Ω ∧
      (∀z∈Ω,∀v:E,Form.eval₂ (P z.1) z.2 (vel z.1 z.2) v= -Form.eval₁ α z.2 v) ∧
      (∀z∈Ω,∀g:G,(z.1,ψ₀.action g z.2)∈Ω ∧
        vel z.1 (ψ₀.action g z.2)=(mfderiv I₀ I₀ (ψ₀.action g) z.2:E→L[ℝ]E) (vel z.1 z.2)) ∧
      (∀z∈Ω,∀v:Dɢ,(mfderiv I₀ 𝓘(ℝ,ℝ) (fun p:M↦μ₀ p v) z.2:E→L[ℝ]ℝ) (vel z.1 z.2)=0) ∧
      ∀z∈Ω,Form.exteriorDerivative (P z.1) z.2=0 ∧
        HasDerivAt (fun t:ℝ↦(show E [⋀^Fin 2]→L[ℝ]ℝ from P t z.2)) (Form.exteriorDerivative α z.2) z.1 := by
  obtain ⟨C,hM,hComp,hZ,hHor,hInv⟩ := exists_actualBookFullGroupBasicComparison
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ H χ ρ Ψ κ B R γ hR hMark hPhase C₀ C₁ hCenter
  let e := C₀.nativeChart
  let q := actualMarkedChartTransverseReadout e
  let j : Z→M := fun y↦e (1,y)
  let β : Z→Z [⋀^Fin 2]→L[ℝ]ℝ := actualTransverseComparisonForm C η₀.form η₁.form j
  let b := actualConvexRadialOneForm β 0
  let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
  let A := actualBookStockFreeMonomial B
  have hStable (l:L) (x:X) (hx:x∈e.source) : (l*x.1,x.2)∈e.source := by
    have h := C₀.stable l (1:H) x hx
    rw [map_one] at h
    exact h
  have hAct (l:L) (x:X) (hx:x∈e.source) : e (l*x.1,x.2)=ψ₀.action (A l) (e x) := by
    have h := C₀.equivariant l (1:H) x hx
    rw [map_one,Subgroup.coe_one,mul_one] at h
    exact h
  have hBase : (1,0)∈e.source ∧ e (1,0)∈C.source ∧
      Form.pullback (E:=E) (F:=F) (C:M→M') η₁.form (e (1,0))=η₀.form (e (1,0)) :=
    ⟨C₀.axis 1,(hZ 1).1,sub_eq_zero.mp (hZ 1).2.2⟩
  obtain ⟨r,hr,_,_,_,hDB,hSrc,hTensor⟩ := exists_actualBookTransverseRadialPrimitive
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ C hComp hM e A (actualBookStockFreeMonomial_smooth B)
    hStable hAct hBase
  obtain ⟨s,hs,_,hSub,_,α,hCtr,hA,hsmooth,_,_,hext⟩ := exists_actualOriginalBookAmbientPrimitive
    ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ C hComp hM e A (actualBookStockFreeMonomial_smooth B)
    hStable hAct hBase
  let O₀ := e.target ∩ q ⁻¹' Metric.ball (0:Z) s
  let U := Metric.ball (0:Z) (min r s)
  have hUr : U⊆Metric.ball (0:Z) r := Metric.ball_subset_ball (min_le_left r s)
  have hUs : U⊆Metric.ball (0:Z) s := Metric.ball_subset_ball (min_le_right r s)
  have hSrcU (l:L) (y:Z) (hy:y∈U) : (l,y)∈e.source :=
    (hSrc l y (Metric.ball_subset_closedBall (hUr hy))).1
  obtain ⟨k,_,hW,hCv,hW0,hWd,_,_,hDU,hO,_,hE,hG,_,hRad⟩ :=
    exists_actualStockWholeGroupRadialCarrier ψ₀ μ₀ H χ ρ Ψ κ B R γ hR hMark hPhase C₀ U
      Metric.isOpen_ball (Metric.mem_ball_self (lt_min hr hs)) hSrcU
  let Q : Z≃L[ℝ](Y×(K→ℂ)) := actualMarkedTransverseNormReadout Ψ
  let W := Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) k
  let O := e.target ∩ q ⁻¹' W
  let F₀ : ℝ×M→M := fun z↦actualStockMarkedRadial e z.1 z.2
  let A₀ : ℝ×M→Z := fun z↦z.1 • q z.2
  let T := ((Set.univ:Set ℝ)×ˢO) ∩ A₀ ⁻¹' W
  have hWU : W⊆U := fun y hy↦hDU (interior_subset (hWd hy))
  have hOO : O⊆O₀ := fun _ hp↦⟨hp.1,hUs (hWU hp.2)⟩
  have hOC : O⊆C.source := hOO.trans hSub
  have hAngularSrc (l:L) (y:Z) (hy:y∈W) : (l,y)∈e.source := hSrcU l y (hWU hy)
  obtain ⟨hT,hStrip,hF₀⟩ := actualStockMarkedRadial_jointlySmooth_openTime e W hW hCv hW0 hAngularSrc
  have hRGood (z:ℝ×M) (hz:z∈T) : z.2∈O ∧ F₀ z∈O ∧ q (F₀ z)=z.1 • q z.2 :=
    ⟨hz.1.2,(hRad z.1 z.2 hz.1.2 hz.2).1,(hRad z.1 z.2 hz.1.2 hz.2).2.1⟩
  have hInvO (g:G) (p:M) (hp:p∈O) : ψ₀.action g p∈O := by
    obtain ⟨l,h,_,hf⟩ := hG g
    exact (hf p hp).1
  have hTok (z:ℝ×M) (hz:z∈T) (g:G) :
      (z.1,ψ₀.action g z.2)∈T ∧ F₀ (z.1,ψ₀.action g z.2)=ψ₀.action g (F₀ z) := by
    obtain ⟨l,h,_,hf⟩ := hG g
    have hp' := hf z.2 hz.1.2
    have hy : z.1 • q z.2∈W := hz.2
    have hh := (actualMarkedTransverseConvexBall_mem_iff ρ χ Ψ hPhase k h (z.1 • q z.2)).1.mpr hy
    have hY : z.1 • q (ψ₀.action g z.2)∈W := by
      have hqval : q (ψ₀.action g z.2)=((q z.2).1,ρ h (q z.2).2) := hp'.2
      rw [hqval]
      have hprod : z.1 • ((q z.2).1,ρ h (q z.2).2)=((z.1 • q z.2).1,ρ h (z.1 • q z.2).2) := by
        apply Prod.ext
        · rfl
        · exact (map_smul (ρ h) z.1 (q z.2).2).symm
      rwa [hprod]
    exact ⟨⟨⟨mem_univ _,hp'.1⟩,hY⟩,(hRad z.1 z.2 hz.1.2 hz.2).2.2 g⟩
  have hq : ContMDiffOn I₀ 𝓘(ℝ,Z) ∞ q O := (actualMarkedChartTransverseReadout_smooth e).mono inter_subset_left
  have hJ₀ : ContMDiff 𝓘(ℝ,Z) Iₓ ∞ (fun y:Z↦((1:L),y)) := by
    have hI : Iₓ=ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,Z) := modelWithCornersSelf_prod
    rw [hI]
    exact contMDiff_const.prodMk contMDiff_id
  have hJ : ContMDiffOn 𝓘(ℝ,Z) I₀ ∞ j W :=
    e.contMDiffOn_toFun.comp hJ₀.contMDiffOn (fun y hy↦hAngularSrc 1 y hy)
  have hMap : MapsTo j W C.source := fun y hy↦(hSrc 1 y (Metric.ball_subset_closedBall (hUr (hWU hy)))).2
  have hBS : ContDiffOn ℝ ∞ β W :=
    (actualTransverseComparisonForm_smooth_closed C η₀.form η₁.form η₀.isSymplectic.1
      η₀.isSymplectic.2.1 η₁.isSymplectic.1 η₁.isSymplectic.2.1 j W hW hJ hMap).1
  have hΔ (p:M) (hp:p∈O) (u v:E) : let P : E→L[ℝ]Z := mfderiv I₀ 𝓘(ℝ,Z) q p
      Form.eval₂ Δ p u v=β (q p) ![P u,P v] :=
    actualMixedOriginalTensor_eq_readout e Δ W β
      (fun l y hy u v↦(hTensor l y (hUr (hWU hy)) u v).trans
        (congrArg (fun z:Z [⋀^Fin 2]→L[ℝ]ℝ↦z ![u.2,v.2]) (hDB y (hUr (hWU hy)))))
      p hp.1 hp.2 u v
  have hα (p:M) (hp:p∈O) : α p=Form.pullback (E:=E) q (show Form Z Z 1 from b) p := hA p (hOO hp)
  have hPhysical := actualRadialOriginalPrimitive_eq_physicalIntegral q O hO hq F₀ T hT hF₀ hRGood
    (fun t ht p hp↦hStrip ⟨ht,hp⟩) β W hCv hBS hW0 (fun _ hp↦hp.2) Δ α hΔ hα
  have hBasic := actualRadialPhysicalPrimitive_basic ψ₀ O F₀ T hT hF₀
    (fun t ht p hp↦hStrip ⟨ht,hp⟩) hTok hInvO (fun z hz↦(hRGood z hz).2.1)
    Δ α hPhysical (fun p hp↦hHor p (hOC hp)) (fun g p hp↦hInv g p (hOC hp))
  let axis : L→M := fun l↦e (l,0)
  let Z₀ := Set.range axis
  have hAxisContinuous : Continuous axis :=
    e.contMDiffOn_toFun.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun l↦C₀.axis l)
  have hCompact : IsCompact Z₀ := isCompact_range hAxisContinuous
  have hZO : Z₀⊆O := by
    rintro p ⟨l,rfl⟩
    exact (hE l 0 hW0).1
  have hCenterExact (p:M) (hp:p∈Z₀) : Form.pullback (C:M→M') η₁.form p=η₀.form p ∧ α p=0 := by
    rcases hp with ⟨l,rfl⟩
    exact ⟨sub_eq_zero.mp (hZ l).2.2,(hCtr l).2⟩
  have hSmO (p:M) : ContDiffOn ℝ ∞ (Form.inChart α p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O) :=
    (hsmooth p).mono (fun _ hx↦⟨hx.1,hOO hx.2⟩)
  have hextO (p:M) (hp:p∈O) : Form.exteriorDerivative α p=Δ p := hext p (hOO hp)
  obtain ⟨D₀,hD₀,hZD,hDO,hDInv,hΩ,hStrip,hX0,hContr,hXInv,hTang,hDTime,_⟩ :=
    exists_actualOriginalMoserInverseFieldOnWindow ψ₀ η₀ μ₀ hη₀ hμ₀ ψ₁ η₁ μ₁ hη₁ hμ₁ C hComp hM
      O Z₀ hO hZO hOC (fun p hp↦(hCenterExact p hp).1) hInvO α hSmO
      hextO (fun p hp↦(hCenterExact p hp).2) hBasic.1 hBasic.2
  have hSmooth := actualOriginalComparisonMoserNativeSection_smoothOn C η₀.form η₁.form
    η₀.isSymplectic.1 η₁.isSymplectic.1 α O hO hSmO
  exact ⟨C,O,D₀,α,hCompact,hO,hZO,hOC,hM,hComp,hInvO,hCenterExact,hextO,hBasic.1,hBasic.2,
    hD₀,hZD,hDO,hDInv,hΩ,hStrip,hX0,hSmooth,hContr,hXInv,hTang,hDTime⟩

end CannasHarness.Chapter28ActualMarkedWholeGroupMoserSeed
