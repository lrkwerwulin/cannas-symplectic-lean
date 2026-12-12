import CannasHarness.Chapter28ActualNativeOrbitProductJetTube
import CannasHarness.Chapter28ActualAmbientStockOpenDiskTube
import CannasHarness.Chapter28ActualStockRelativeIntegralTransition
import CannasHarness.Chapter28ActualStockAxisGeometry
import CannasHarness.Chapter28ActualBookMarkedMomentCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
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

def actualOriginalStockOpenTransverseDisk (r:ℝ) : Opens F := ⟨Metric.ball 0 r,Metric.isOpen_ball⟩

def actualOriginalStockOpenTransverseDisk_center (r:ℝ) (hr:0<r) :
    actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r :=
  ⟨0,Metric.mem_ball_self hr⟩

def actualOriginalStockOpenTransverseDisk_rotate (r:ℝ) (c:C)
    (x:actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r) :
    actualOriginalStockOpenTransverseDisk (I:=I) (Y:=Y) r :=
  ⟨actualStockTransverseRotation Y c x.val,by
    change dist (actualStockTransverseRotation Y c x.val) 0<r
    rw [dist_zero_right,actualStockTransverseRotation_norm]
    have h : dist x.val 0<r := x.property
    exact (dist_zero_right x.val) ▸ h⟩

private theorem actualDiskFullMark_injective (B : Basis (I⊕J) ℤ (N→ℤ)) :
    Injective (integerTorusHom (fun n i↦B i n)) := by
  classical
  let P := Pi.basisFun ℤ N
  have hP : (fun n j↦P j n)=(fun n j:N↦if n=j then (1:ℤ) else 0) := by
    funext n j
    by_cases h:n=j
    · subst j
      simp [P,Pi.basisFun_apply]
    · simp [P,Pi.basisFun_apply,h]
  have hRead (a:(I⊕J)→Circle) :
      actualStockRelativeMark B P a=integerTorusHom (fun n i↦B i n) a := by
    have h := actualStockRelativeMark_ambient B P a
    rwa [hP,actualStockMonomial_identity] at h
  intro x y h
  have he : actualStockRelativeMark B P x=actualStockRelativeMark B P y :=
    (hRead x).trans (h.trans (hRead y).symm)
  calc
    x=actualStockRelativeMark P B (actualStockRelativeMark B P x) :=
      (actualStockRelativeMark_inverse B P x).symm
    _=actualStockRelativeMark P B (actualStockRelativeMark B P y) :=
      congrArg (actualStockRelativeMark P B) he
    _=y := actualStockRelativeMark_inverse B P y

/-- For the exact full original stabilizer mark, the literal free
complement already separates the entire original orbit, with no
unverified orbit injectivity witness. -/
theorem actualOriginalStockMarkedDisk_freeOrbit_injective
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*C)
    (hMark:∀c:C,(χ.symm c).val=integerTorusHom (fun n i↦B (Sum.inl i) n) c) :
    Injective (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) := by
  let β := actualBookStockFreeMonomial B
  let α := integerTorusHom (fun n i↦B (Sum.inl i) n)
  let F₀ := integerTorusHom (fun n i↦B i n)
  intro a b h
  change ψ.action (β a) p=ψ.action (β b) p at h
  have hFix : β (a⁻¹*b)∈ψ.stabilizer p := by
    change ψ.action (β (a⁻¹*b)) p=p
    rw [map_mul,map_inv,ψ.mul,←h,←ψ.mul,inv_mul_cancel,ψ.one]
  let q : ψ.stabilizer p := ⟨β (a⁻¹*b),hFix⟩
  let c := χ q
  have hEq : α c=β (a⁻¹*b) := by
    have hq : χ.symm c=q := χ.symm_apply_apply q
    have hh := hMark c
    rw [hq] at hh
    exact hh.symm
  have ha : F₀ (Sum.elim c (1:L))=α c := by
    have h₁ := actualStockMonomial_sum_elim (fun n i↦B i n) c (1:L)
    change F₀ (Sum.elim c (1:L))=α c*β 1 at h₁
    rwa [map_one,mul_one] at h₁
  have hb : F₀ (Sum.elim (1:C) (a⁻¹*b))=β (a⁻¹*b) := by
    have h₁ := actualStockMonomial_sum_elim (fun n i↦B i n) (1:C) (a⁻¹*b)
    change F₀ (Sum.elim (1:C) (a⁻¹*b))=α 1*β (a⁻¹*b) at h₁
    rwa [map_one,one_mul] at h₁
  have hp := actualDiskFullMark_injective B (ha.trans (hEq.trans hb.symm))
  have hh : (1:L)=a⁻¹*b := funext (fun j↦congrFun hp (Sum.inr j))
  exact inv_mul_eq_one.mp hh.symm

variable [FiniteDimensional ℝ Y] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- From the marked **local** original equivariant smooth disk and
its genuine complementary native derivative blocks, construct a
uniform whole-orbit chart with a centered open product source. No
local inverse, compact orbit tube, or model Hamiltonian is supplied.
Existence of such a disk from arbitrary original toric data is not
part of this theorem. -/
theorem exists_actualOriginalStockWholeOrbitChart_from_markedDisk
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
          ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) c) (e x)) := by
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
  rw [modelWithCornersSelf_prod]
  refine ⟨δ,e,hδ,hE,?_,?_⟩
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

#print axioms actualOriginalStockMarkedDisk_freeOrbit_injective
#print axioms exists_actualOriginalStockWholeOrbitChart_from_markedDisk
end CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
