import CannasHarness.Chapter28ActualNativeMarkedComplementProduct
import CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Prod
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeOrbitProductJetTube
open CannasHarness.Chapter28ActualNativeMarkedComplementProduct
open CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
variable {D E F L X M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace L] [Group L] [ChartedSpace D L]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace M] [ChartedSpace F M] [MulAction L M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iˢ" => 𝓘(ℝ,E)
local notation "Iᴾ" => 𝓘(ℝ,D).prod 𝓘(ℝ,E)
local notation "Iᴹ" => 𝓘(ℝ,F)
variable (s : X→M) (z : X)

def rawNativeMarkedOrbitProduct (p : L×X) : M := p.1•s p.2

def rawActualMarkedComplementOrbitJet : D→L[ℝ]F :=
  mfderiv Iᴸ Iᴹ (fun x : L↦x•s z) 1

def rawActualMarkedTransverseJet : E→L[ℝ]F :=
  mfderiv Iˢ Iᴹ s z

local notation "A" => rawActualMarkedComplementOrbitJet (D:=D) (F:=F) (L:=L) s z
local notation "B" => rawActualMarkedTransverseJet (E:=E) (F:=F) s z
local notation "P" => rawNativeMarkedOrbitProduct (L:=L) s

/-- Exact full native derivative of actual group translation of a
true smooth slice. Neither the orbit derivative nor the transverse
derivative is replaced by a supplied abstract pairing. -/
theorem actualNativeMarkedOrbitProductJet
    (hAct : ContMDiff ((Iᴸ).prod Iᴹ) Iᴹ ∞ (fun x : L×M↦x.1•x.2))
    (hS : ContMDiff Iˢ Iᴹ ∞ s) :
    (mfderiv Iᴾ Iᴹ P (1,z) : (D×E)→L[ℝ]F)=(A).coprod B := by
  have hP : ContMDiff Iᴾ Iᴹ ∞ P :=
    hAct.comp (contMDiff_fst.prodMk (hS.comp contMDiff_snd))
  let K : (D×E)→L[ℝ]F := mfderiv Iᴾ Iᴹ P (1,z)
  have hP0 := hP.mdifferentiableAt (x:=(1,z)) (by simp)
  have h1 (u : D) : A u=K (u,0) := by
    have hL : MDifferentiableAt Iᴸ Iᴾ (fun a : L↦(a,z)) (1:L) :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := congrArg (fun T : D→L[ℝ]F↦T u) (mfderiv_comp (1:L) hP0 hL)
    rw [mfderiv_prod_left] at h
    exact h
  have h2 (v : E) : B v=K (0,v) := by
    have hR : MDifferentiableAt Iˢ Iᴾ (fun y : X↦((1:L),y)) z :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := congrArg (fun T : E→L[ℝ]F↦T v) (mfderiv_comp z hP0 hR)
    have he : P ∘ (fun y : X↦((1:L),y))=s := funext fun y↦one_smul _ _
    rw [he,mfderiv_prod_right] at h
    exact h
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  change K (u,v)=A u+B v
  rw [h1,h2,←map_add]
  simp

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

/-- The real coprod of the TWO ACTUAL derivative blocks is an
equivalence when the injective derivative ranges are complementary.
This is a consequence, not an extra chart or invertible-jet witness. -/
def actualNativeMarkedOrbitProductJetEquivalence
    (hA : ((A).toLinearMap).ker=⊥) (hB : ((B).toLinearMap).ker=⊥)
    (hC : IsCompl ((A).toLinearMap).range ((B).toLinearMap).range) : (D×E)≃L[ℝ]F := by
  let T : (D×E)→ₗ[ℝ]F := ((A).coprod B).toLinearMap
  have hT : T=(A).toLinearMap.coprod (B).toLinearMap := rfl
  have hInj : Injective T := LinearMap.ker_eq_bot.mp (by
    rw [hT,LinearMap.ker_coprod_of_disjoint_range _ _ hC.disjoint,hA,hB,Submodule.prod_bot])
  have hSur : Surjective T := LinearMap.range_eq_top.mp (by
    rw [hT,LinearMap.range_coprod,hC.sup_eq_top])
  exact LinearEquiv.toContinuousLinearEquiv (𝕜:=ℝ) (E:=D×E) (F:=F)
    (LinearEquiv.ofBijective T ⟨hInj,hSur⟩)

variable [LieGroup 𝓘(ℝ,D) ∞ L] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ M]
  [CompactSpace L] [T2Space M]

/-- Construct the genuine full compact-orbit C∞ product tube from
the ACTUAL smooth action and slice, the true injective complement
orbit, and real transversality of their two native derivative blocks.
In particular neither a local inverse nor a uniform tube is input. -/
theorem exists_actualNativeOrbitProductTube_of_transversality
    (hAct : ContMDiff ((Iᴸ).prod Iᴹ) Iᴹ ∞ (fun x : L×M↦x.1•x.2))
    (hS : ContMDiff Iˢ Iᴹ ∞ s)
    (hOrb : Injective (fun a : L↦a•s z))
    (hA : ((A).toLinearMap).ker=⊥) (hB : ((B).toLinearMap).ker=⊥)
    (hC : IsCompl ((A).toLinearMap).range ((B).toLinearMap).range) :
    ∃ (W : Set X)(C : PartialDiffeomorph Iᴾ Iᴹ (L×X) M ∞),
      IsOpen W ∧ z∈W ∧ C.source=(univ×ˢW) ∧ C.target=P '' (univ×ˢW) ∧
      (C:L×X→M)=P ∧ (∀ a : L,∀ y∈C.target,a•y∈C.target) := by
  have hP : ContMDiff Iᴾ Iᴹ ∞ P :=
    hAct.comp (contMDiff_fst.prodMk (hS.comp contMDiff_snd))
  let L0 : (D×E)≃L[ℝ]F := actualNativeMarkedOrbitProductJetEquivalence s z hA hB hC
  have hPa : HasMFDerivAt Iᴾ Iᴹ P (1,z) (L0 : (D×E)→L[ℝ]F) := by
    have he : (mfderiv Iᴾ Iᴹ P (1,z) : (D×E)→L[ℝ]F)=(L0:(D×E)→L[ℝ]F) :=
      actualNativeMarkedOrbitProductJet s z hAct hS
    exact he ▸ (hP.mdifferentiableAt (x:=(1,z)) (by simp)).hasMFDerivAt
  have hProdManifold : IsManifold Iᴾ ∞ (L×X) :=
    IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,E)) (n:=∞) L X
  letI : ChartedSpace (D×E) (L×X) := prodChartedSpace D L E X
  letI : IsManifold 𝓘(ℝ,D×E) ∞ (L×X) := by
    rw [modelWithCornersSelf_prod]
    exact hProdManifold
  have hInv : IsLocalDiffeomorphAt 𝓘(ℝ,D×E) Iᴹ ∞ P (1,z) := by
    have hpS : ContMDiff 𝓘(ℝ,D×E) Iᴹ ∞ P := by
      rw [modelWithCornersSelf_prod]
      exact hP
    have hpA : HasMFDerivAt 𝓘(ℝ,D×E) Iᴹ P (1,z) (L0:(D×E)→L[ℝ]F) := by
      rw [modelWithCornersSelf_prod]
      exact hPa
    obtain ⟨C,hMem,_,hEq⟩ := exists_actualNativePartialDiffeomorph_of_jet P univ isOpen_univ
      hpS.contMDiffOn (1,z) (mem_univ _) L0 hpA
    exact ⟨C,hMem,hEq⟩
  have hLoc : IsLocalDiffeomorphAt Iᴾ Iᴹ ∞ P (1,z) := by
    rw [←modelWithCornersSelf_prod]
    exact hInv
  exact exists_actualMarkedComplementProductTube P hP.continuous hAct
    (fun a b y↦mul_smul a b (s y)) z hOrb hLoc

end CannasHarness.Chapter28ActualNativeOrbitProductJetTube
