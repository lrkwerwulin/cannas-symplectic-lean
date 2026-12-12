import CannasHarness.Chapter28ActualMarkedFreeComplementTubeIsolation
import CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeMarkedComplementProduct
open CannasHarness.Chapter28ActualMarkedFreeComplementTubeIsolation
open CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
variable {D E F L X M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace L] [Group L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace M] [ChartedSpace F M] [MulAction L M]
local notation "Iᴾ" => 𝓘(ℝ,D).prod 𝓘(ℝ,E)
local notation "Iᴹ" => 𝓘(ℝ,F)

/-- The actual left translation of the complement coordinate,
not a possible uncalibrated change of torus marking. -/
def actualMarkedProductLeftTranslation (a : L) :
    Diffeomorph Iᴾ Iᴾ (L×X) (L×X) ∞ := by
  let f (p : L×X) : L×X := (a*p.1,p.2)
  let g (p : L×X) : L×X := (a⁻¹*p.1,p.2)
  refine ⟨⟨f,g,fun p↦Prod.ext (inv_mul_cancel_left a p.1) rfl,
    fun p↦Prod.ext (mul_inv_cancel_left a p.1) rfl⟩,?_,?_⟩
  · exact (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  · exact (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd

/-- The actual action by one fixed complementary group element,
with the inverse action and both C∞ assertions. -/
def actualMarkedTargetTranslation
    (hs : ContMDiff (𝓘(ℝ,D).prod Iᴹ) Iᴹ ∞ (fun p : L×M↦p.1•p.2))
    (a : L) : Diffeomorph Iᴹ Iᴹ M M ∞ :=
  ⟨⟨fun x↦a•x,fun x↦a⁻¹•x,inv_smul_smul a,fun x↦by change a•(a⁻¹•x)=x; rw [←mul_smul,mul_inv_cancel,one_smul]⟩,
    hs.comp (contMDiff_const.prodMk contMDiff_id),
    hs.comp (contMDiff_const.prodMk contMDiff_id)⟩

variable [T2Space M] [CompactSpace L]

/-- Promote the actual local C∞ inverse at (1,z), and an injective
true complementary orbit, to an actual uniform open product chart
around the complete orbit. The target is exactly the open image
of the same raw original map; an original global tube is not input. -/
theorem exists_actualMarkedComplementProductTube
    (f : L×X→M) (hc : Continuous f)
    (hs : ContMDiff (𝓘(ℝ,D).prod Iᴹ) Iᴹ ∞ (fun p : L×M↦p.1•p.2))
    (hEqv : ∀ (a b : L) (x : X),f (a*b,x)=a•f (b,x))
    (z : X) (hOrb : Injective (fun a : L↦f (a,z)))
    (h0 : IsLocalDiffeomorphAt Iᴾ Iᴹ ∞ f (1,z)) :
    ∃ (W : Set X) (C : PartialDiffeomorph Iᴾ Iᴹ (L×X) M ∞),
      IsOpen W ∧ z∈W ∧
      C.source=(univ×ˢW) ∧ C.target=f '' (univ×ˢW) ∧ (C:L×X→M)=f ∧
      (∀ a : L,∀ y∈C.target,a•y∈C.target) := by
  obtain ⟨A,hA,hf⟩ := h0
  obtain ⟨U,V,hU,hV,h1,hz,hUV⟩ := isOpen_prod_iff.mp A.open_source 1 z hA
  have hInj : InjOn f (U×ˢV) := by
    intro p hp q hq he
    exact A.toPartialEquiv.injOn (hUV hp) (hUV hq)
      ((hf (hUV hp)).symm.trans (he.trans (hf (hUV hq))))
  obtain ⟨W,hW,hzW,hWV,hFW⟩ := exists_actualMarkedComplement_uniformInjOn f hc hEqv z hOrb U hU
    h1 V hV hz hInj
  let S : Set (L×X) := univ×ˢW
  have hLocal : IsLocalDiffeomorphOn Iᴾ Iᴹ ∞ f S := by
    intro p
    let a := p.val.1
    let B := (actualMarkedProductLeftTranslation (X:=X) (E:=E) (D:=D) a⁻¹).toPartialDiffeomorph
    let K := (actualMarkedTargetTranslation (D:=D) (F:=F) hs a).toPartialDiffeomorph
    have hB : B p.val∈A.source := by
      apply hUV
      change (a⁻¹*a,p.val.2)∈U×ˢV
      rw [inv_mul_cancel]
      exact ⟨h1,hWV p.property.2⟩
    let P := (B.trans A).trans K
    refine ⟨P,⟨⟨mem_univ _,hB⟩,mem_univ _⟩,?_⟩
    intro q hq
    have hqB : (a⁻¹*q.1,q.2)∈A.source := hq.1.2
    change f q=a • A (a⁻¹*q.1,q.2)
    rw [←hf hqB,←hEqv,mul_inv_cancel_left]
  obtain ⟨C,hCS,hCT,hCF⟩ := exists_actualPartialDiffeomorph_from_injOn (I:=Iᴾ) (J:=Iᴹ) f S
    (isOpen_univ.prod hW) (1,z) hLocal hFW
  refine ⟨W,C,hW,hzW,hCS,hCT,hCF,?_⟩
  intro a y hy
  rw [hCT] at hy ⊢
  obtain ⟨p,hp,rfl⟩ := hy
  exact ⟨(a*p.1,p.2),⟨mem_univ _,hp.2⟩,hEqv a p.1 p.2⟩

end CannasHarness.Chapter28ActualNativeMarkedComplementProduct
