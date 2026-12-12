import CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
import CannasHarness.Chapter28ActualNativeAmbientDiskCoprodJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockFullProductJetTube
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualNativeAmbientDiskCoprodJet
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockMonomialComposition
open CannasHarness.Chapter28ActualStockRelativeIntegralTransition
open CannasHarness.Chapter28ActualNativeOrbitProductJetTube
open CannasHarness.Chapter28ActualAmbientStockOpenDiskTube

variable {I J N Y E M:Type} [Fintype I] [Fintype J] [Fintype N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "F" => (Y×(I→ℂ))
local notation "X" => (L×F)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᵗ" => 𝓘(ℝ,F)
local notation "Iᴾ" => (Iᴸ.prod Iᵗ)
local notation "Iₓ" => 𝓘(ℝ,D×F)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance stockFullAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockFreeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockFreeLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J
local instance stockProductAtlas : ChartedSpace (D×F) X := prodChartedSpace D L F F

variable [FiniteDimensional ℝ Y] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Recover the original ambient chart's full native coprod jet.
The same actual product chart is used for the equivariance formula,
the true translated-disk values, and the transverse derivative. -/
theorem exists_actualOriginalStockFullProductJetTube
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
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
    ∃ (δ:ℝ)(e:PartialDiffeomorph Iₓ Iₘ X M ∞),0<δ ∧ e.source=univ×ˢMetric.ball (0:F) δ ∧
      (∀l:L,(l,0)∈e.source ∧ e (l,0)=ψ.action (actualBookStockFreeMonomial B l) p) ∧
      (∀(l:L)(c:C)(x:X),x∈e.source→
        (l*x.1,actualStockTransverseRotation Y c x.2)∈e.source ∧
        e (l*x.1,actualStockTransverseRotation Y c x.2)=
          ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) c) (e x)) ∧
      (∀x∈e.source,∃a:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r,
        a.val=x.2 ∧ e x=ψ.action (actualBookStockFreeMonomial B x.1) (s a)) ∧
      (mfderiv Iₓ Iₘ (e:X→M) (1,0):(D×F)→L[ℝ]E)=
        (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1:D→L[ℝ]E).coprod
          (mfderiv Iᵗ Iₘ s (actualOriginalStockOpenTransverseDisk_center r hr):F→L[ℝ]E) := by
  let U := actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r
  let z : U := actualOriginalStockOpenTransverseDisk_center r hr
  let β := actualBookStockFreeMonomial B
  let α := integerTorusHom (fun n i↦B (Sum.inl i) n)
  letI : MulAction L M :=
    { smul := fun l x↦ψ.action (β l) x
      one_smul := fun x↦(congrArg (fun g:G↦ψ.action g x) (map_one β)).trans (ψ.one x)
      mul_smul := fun a b x↦(congrArg (fun g:G↦ψ.action g x) (map_mul β a b)).trans (ψ.mul _ _ _) }
  have hAct : ContMDiff (Iᴸ.prod Iₘ) Iₘ ∞ (fun x:L×M↦x.1•x.2) :=
    ψ.smooth.comp (((actualBookStockFreeMonomial_smooth B).comp contMDiff_fst).prodMk contMDiff_snd)
  have hBase : s z=p := hCenter
  have hOrb : Injective (fun a:L↦a•s z) := by
    change Injective (fun a:L↦ψ.action (β a) (s z))
    rw [hBase]
    exact actualOriginalStockMarkedDisk_freeOrbit_injective ψ p B χ hMark
  let J₁ : D→L[ℝ]E := rawActualMarkedComplementOrbitJet («D»:=D) («F»:=E) («L»:=L) s z
  let J₂ : F→L[ℝ]E := rawActualMarkedTransverseJet (E:=F) («F»:=E) s z
  have hJ₁ : J₁=(mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (β l) p) 1:D→L[ℝ]E) := by
    change (mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (β l) (s z)) 1:D→L[ℝ]E)=_
    rw [hBase]
  have hJ₂ : J₂=(mfderiv Iᵗ Iₘ s z:F→L[ℝ]E) := rfl
  have hK₁ : J₁.toLinearMap.ker=⊥ := by
    rw [hJ₁]
    exact LinearMap.ker_eq_bot.mpr hA
  have hK₂ : J₂.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr hD
  have hJ : IsCompl J₁.toLinearMap.range J₂.toLinearMap.range := by
    rw [hJ₁,hJ₂]
    exact hComp
  obtain ⟨W,K,hW,hzW,hK,_hT,hKValue,_hInv⟩ := exists_actualNativeOrbitProductTube_of_transversality
    s z hAct hS hOrb hK₁ hK₂ hJ
  obtain ⟨δ,e,hδ,hE,hValue⟩ := exists_actualAmbientStockUniformDiskTube U z rfl W hW hzW K hK
  have hActual (x:X) (hx:x∈e.source) : ∃a:U,a.val=x.2 ∧ e x=ψ.action (β x.1) (s a) := by
    obtain ⟨a,ha,_,h⟩ := hValue x hx
    rw [hKValue] at h
    exact ⟨a,ha,h⟩
  have hCenter0 : ((1:L),(0:F))∈e.source := by
    rw [hE]
    exact ⟨mem_univ _,Metric.mem_ball_self hδ⟩
  have hRaw := actualAmbientOpenDiskProduct_coprodJet U z rfl s hAct hS e hCenter0 hActual
  change (mfderiv Iᴾ Iₘ (e:X→M) (1,0):(D×F)→L[ℝ]E)=J₁.coprod J₂ at hRaw
  rw [hJ₁,hJ₂] at hRaw
  rw [modelWithCornersSelf_prod]
  refine ⟨δ,e,hδ,hE,?_,?_,hActual,hRaw⟩
  · intro l
    have h : (l,(0:F))∈e.source := by
      rw [hE]
      exact ⟨mem_univ _,Metric.mem_ball_self hδ⟩
    obtain ⟨a,ha,hAct⟩ := hActual (l,0) h
    have he : a=z := Subtype.ext ha
    refine ⟨h,?_⟩
    rwa [he,hBase] at hAct
  · intro l c x hx
    let q : X := (l*x.1,actualStockTransverseRotation Y c x.2)
    have hb : x.2∈Metric.ball (0:F) δ := (hE ▸ hx).2
    have hq : q∈e.source := by
      rw [hE]
      refine ⟨mem_univ _,?_⟩
      change dist (actualStockTransverseRotation Y c x.2) 0<δ
      rw [dist_zero_right,actualStockTransverseRotation_norm]
      have hc : dist x.2 0<δ := hb
      exact (dist_zero_right x.2) ▸ hc
    obtain ⟨a,ha,hxval⟩ := hActual x hx
    obtain ⟨b,hb',hqval⟩ := hActual q hq
    have hR : actualOriginalStockOpenTransverseDisk_rotate r c a=b := by
      apply Subtype.ext
      change actualStockTransverseRotation Y c a.val=b.val
      rw [ha,hb']
    have he := hEquiv c a
    rw [hR] at he
    refine ⟨hq,?_⟩
    change e q=ψ.action (β l*α c) (e x)
    rw [hqval,hxval,he]
    change ψ.action (β (l*x.1)) (ψ.action (α c) (s a))=
      ψ.action (β l*α c) (ψ.action (β x.1) (s a))
    simp only [map_mul,←ψ.mul]
    congr 1
    ac_rfl

#print axioms exists_actualOriginalStockFullProductJetTube
end CannasHarness.Chapter28ActualOriginalStockFullProductJetTube
