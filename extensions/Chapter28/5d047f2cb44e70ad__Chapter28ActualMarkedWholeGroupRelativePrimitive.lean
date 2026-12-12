import CannasHarness.Chapter28ActualNativeRadialPrimitiveBasic
import CannasHarness.Chapter28ActualStockRadialOpenTime

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Module
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive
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

section Pull
variable {T D Y E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace T] [ChartedSpace D T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₓ" => 𝓘(ℝ,D×Y)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance pullbackMixedAtlas : ChartedSpace (D×Y) (T×Y) := prodChartedSpace D T Y Y

/-- The actual transverse tensor readout identifies the full
original tangent two-form through the true native inverse jet. -/
theorem actualMixedOriginalTensor_eq_readout
    (e:PartialDiffeomorph Iₓ Iₘ (T×Y) M ∞) (Δ:Form E M 2)
    (W:Set Y) (B:Y→Y [⋀^Fin 2]→L[ℝ]ℝ)
    (hTensor:∀t:T,∀y∈W,∀u v:D×Y,
      Form.eval₂ (Form.pullback (E:=D×Y) (e:T×Y→M) Δ) (t,y) u v=B y ![u.2,v.2])
    (p:M) (hp:p∈e.target) (hW:(e.symm p).2∈W) (u v:E) :
    let q := actualMarkedChartTransverseReadout e
    let P : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
    Form.eval₂ Δ p u v=B (q p) ![P u,P v] := by
  let x := e.symm p
  let T₀ : E→L[ℝ](D×Y) := mfderiv Iₘ Iₓ (e.symm:M→T×Y) p
  let T₁ : (D×Y)→L[ℝ]E := mfderiv Iₓ Iₘ (e:T×Y→M) x
  let q := actualMarkedChartTransverseReadout e
  let P : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
  have hP : P=(ContinuousLinearMap.snd ℝ D Y).comp T₀ := actualMarkedChartTransverseReadout_deriv e p hp
  have hT (z:E) : T₁ (T₀ z)=z := congrArg (fun A:E→L[ℝ]E↦A z) (actualMarkedChart_native_rightInverse e p hp)
  have hE : e x=p := e.right_inv hp
  have hu (u:E) : P u=(T₀ u).2 := congrArg (fun A:E→L[ℝ]Y↦A u) hP
  have h := actualLocalPullback_eval₂ Δ (e:T×Y→M) x (T₀ u) (T₀ v)
  calc
    Form.eval₂ Δ p u v=Form.eval₂ Δ (e x) (T₁ (T₀ u)) (T₁ (T₀ v)) := by rw [hE,hT u,hT v]
    _=Form.eval₂ (Form.pullback (E:=D×Y) (e:T×Y→M) Δ) x (T₀ u) (T₀ v) := h.symm
    _=B (q p) ![(T₀ u).2,(T₀ v).2] := hTensor x.1 x.2 hW (T₀ u) (T₀ v)
    _=B (q p) ![P u,P v] := by rw [hu u,hu v]
end Pull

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

/-- Actual full-group relative primitive for the genuine original
stock marked comparison between the two given native affine charts.
No angular-only proxy, averaged arbitrary one-form, or guessed
source extension stands in for the actual original radial integral. -/
theorem exists_actualMarkedWholeGroupRelativePrimitive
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
    ∃ C:PartialDiffeomorph I₀ I₁ M M' ∞,∃ O:Set M,∃α:Form E M 1,
      let Δ : Form E M 2 := Form.pullback (C:M→M') η₁.form-η₀.form
      let e := C₀.nativeChart
      let q := actualMarkedChartTransverseReadout e
      let β : Z→Z [⋀^Fin 2]→L[ℝ]ℝ :=
        actualTransverseComparisonForm C η₀.form η₁.form (fun z:Z↦e (1,z))
      IsOpen O ∧ O⊆C.source ∧
      (∀p∈O,μ₁ (C p)=μ₀ p) ∧
      (∀g:G,∀p∈O,ψ₀.action g p∈O ∧ C (ψ₀.action g p)=ψ₁.action g (C p)) ∧
      (∀l:L,e (l,0)∈O ∧ α (e (l,0))=0) ∧
      (∀p∈O,α p=Form.pullback (E:=E) q (show Form Z Z 1 from actualConvexRadialOneForm β 0) p) ∧
      (∀p:M, ContDiffOn ℝ ∞ (Form.inChart α p) ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' O)) ∧
      (∀p∈O,Form.exteriorDerivative α p=Δ p) ∧
      (∀g:G,∀p∈O,Form.pullback (ψ₀.action g) α p=α p) ∧
      ∀p∈O,∀v:Dɢ,Form.eval₁ α p (ψ₀.fundamental v p)=0 := by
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
  exact ⟨C,O,α,hO,hOC,fun p hp↦hM p (hOC hp),fun g p hp↦⟨hInvO g p hp,(hComp g p (hOC hp)).2⟩,
    fun l↦⟨(hE l 0 hW0).1,(hCtr l).2⟩,hα,
    fun p↦(hsmooth p).mono (fun _ hx↦⟨hx.1,hOO hx.2⟩),
    fun p hp↦hext p (hOO hp),hBasic.1,hBasic.2⟩

end CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive
