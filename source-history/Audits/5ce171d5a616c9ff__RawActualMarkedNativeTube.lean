import CannasHarness.Chapter28ActualNativeOrbitProductJetTube
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace RawActualMarkedNativeTube
open CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
open CannasHarness.Chapter28ActualNativeMarkedComplementProduct
open CannasHarness.Chapter28ActualNativeOrbitProductJetTube
open CannasHarness.Chapter29StandardCircleProductManifold

def rawShift (x : ℝ) := x+2

/-- Start only with an actual derivative in a genuine proper open
window. Check the true inverse at a different image point, not an
identity inverse supplied as theorem input. -/
theorem raw_native_shift_open_inverse :
    ∃ C : PartialDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞,
      (0:ℝ)∈C.source ∧ (2:ℝ)∈C.target ∧ C 0=2 ∧ C.symm 2=0 ∧ C.source⊆Ioo (-1:ℝ) 1 := by
  have hS : ContDiff ℝ ∞ rawShift := contDiff_id.add contDiff_const
  have hd : HasFDerivAt rawShift (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0:ℝ)).add_const 2
  obtain ⟨C,h0,hC,hEq⟩ := exists_actualNativePartialDiffeomorph_of_jet rawShift
    (Ioo (-1:ℝ) 1) isOpen_Ioo hS.contMDiff.contMDiffOn 0 (by norm_num)
    (ContinuousLinearEquiv.refl ℝ ℝ) hd.hasMFDerivAt
  have he : C 0=2 := (hEq h0).symm.trans (by norm_num [rawShift])
  have ht : (2:ℝ)∈C.target := he ▸ C.map_source h0
  exact ⟨C,h0,ht,he,(congrArg (fun t : ℝ↦C.symm t) he.symm).trans (C.left_inv h0),hC⟩

abbrev G := Unit→Circle
abbrev D := CircleProductModel Unit
abbrev M := G×ℝ
local notation "IP" => 𝓘(ℝ,D).prod 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,D×ℝ)
local instance rawCircleAtlas : ChartedSpace D G := standardCircleProductChartedSpace Unit
local instance rawCircleLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup Unit
local instance rawProductAtlas : ChartedSpace (D×ℝ) M := prodChartedSpace D G ℝ ℝ

local instance rawCircleRotation : MulAction G M where
  smul a p := (a*p.1,p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul a b p := Prod.ext (mul_assoc a b p.1) rfl

def rawShiftCylinder (p : M) : M := (p.1,p.2+2)

/-- The actual nontrivial complementary circle moves along the
full original center orbit. The entire translated circle at height
2 is in the true target open image, and the exact raw coordinates
remain unchanged at every angle. -/
theorem raw_true_circle_product_open_tube :
    ∃ (W : Set ℝ)(C : PartialDiffeomorph IP IM (G×ℝ) M ∞),
      (0:ℝ)∈W ∧ (∀a:G,(a,(2:ℝ))∈C.target ∧ C (a,0)=(a,2)) := by
  let C₀ : Diffeomorph IP IP M M ∞ := ⟨⟨rawShiftCylinder,fun p↦(p.1,p.2-2),
    fun p↦Prod.ext rfl (by change (p.2+2)-2=p.2;ring),
    fun p↦Prod.ext rfl (by change (p.2-2)+2=p.2;ring)⟩,
    contMDiff_fst.prodMk ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd),
    contMDiff_fst.prodMk ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)⟩
  have hAct : ContMDiff (𝓘(ℝ,D).prod IM) IM ∞ (fun p : G×M↦p.1•p.2) := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hLoc : IsLocalDiffeomorphAt IP IM ∞ rawShiftCylinder (1,0) := by
    rw [modelWithCornersSelf_prod]
    exact C₀.isLocalDiffeomorph _
  have hEq (a b : G) (x : ℝ) : rawShiftCylinder (a*b,x)=a•rawShiftCylinder (b,x) := rfl
  have hOrb : Injective (fun a : G↦rawShiftCylinder (a,0)) := fun _ _ h↦congrArg Prod.fst h
  obtain ⟨W,C,_hW,h0,_hS,hT,hF,_hInvariant⟩ :=
    exists_actualMarkedComplementProductTube rawShiftCylinder C₀.continuous hAct hEq 0 hOrb hLoc
  refine ⟨W,C,h0,?_⟩
  intro a
  have hRaw : rawShiftCylinder (a,0)=(a,2) := by
    exact Prod.ext rfl (by change (0:ℝ)+2=2;norm_num)
  have hCa : C (a,0)=(a,2) := (congrFun hF (a,0)).trans hRaw
  refine ⟨?_,hCa⟩
  rw [hT]
  exact ⟨(a,0),⟨mem_univ _,h0⟩,hRaw⟩

end RawActualMarkedNativeTube

#print axioms CannasHarness.Chapter28ActualMarkedFreeComplementTubeIsolation.exists_actualMarkedComplement_uniformInjOn
#print axioms CannasHarness.Chapter28ActualOpenVectorInverseWindow.exists_actualOpenVectorPartialDiffeomorph
#print axioms CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow.actualNativePartialChart
#print axioms CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow.exists_actualNativePartialDiffeomorph_of_jet
#print axioms CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph.exists_actualPartialDiffeomorph_from_injOn
#print axioms CannasHarness.Chapter28ActualNativeMarkedComplementProduct.actualMarkedProductLeftTranslation
#print axioms CannasHarness.Chapter28ActualNativeMarkedComplementProduct.actualMarkedTargetTranslation
#print axioms CannasHarness.Chapter28ActualNativeMarkedComplementProduct.exists_actualMarkedComplementProductTube
#print axioms CannasHarness.Chapter28ActualNativeOrbitProductJetTube.actualNativeMarkedOrbitProductJet
#print axioms CannasHarness.Chapter28ActualNativeOrbitProductJetTube.actualNativeMarkedOrbitProductJetEquivalence
#print axioms CannasHarness.Chapter28ActualNativeOrbitProductJetTube.exists_actualNativeOrbitProductTube_of_transversality
#print axioms RawActualMarkedNativeTube.raw_native_shift_open_inverse
#print axioms RawActualMarkedNativeTube.raw_true_circle_product_open_tube
