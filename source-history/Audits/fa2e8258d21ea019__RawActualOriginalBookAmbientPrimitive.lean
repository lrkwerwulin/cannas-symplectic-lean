import CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace RawActualOriginalBookAmbientPrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualTransverseGermExtension
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Chapter28ActualMarkedAmbientExactPrimitive
open CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive
open CannasHarness.Chapter28ActualPrimitiveBasicFromReadout

abbrev P := ℝ×ℝ
abbrev V := ℝ×P
local notation "A₁" => (P [⋀^Fin 1]→L[ℝ]ℝ)
local notation "Iᵥ" => 𝓘(ℝ,V)
local instance rawPlaneMixedAtlas : ChartedSpace V V := prodChartedSpace ℝ ℝ P P
local instance rawPlaneMixedManifold : IsManifold Iᵥ ∞ V := by
  rw [show rawPlaneMixedAtlas=chartedSpaceSelf V from chartedSpaceSelf_prod]
  infer_instance

def dy : A₁ := ofSubsingletonLIE (0:Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
def bLin : P→L[ℝ]A₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dy

def A : P [⋀^Fin 2]→L[ℝ]ℝ := alternatizeUncurryFin bLin
def T : Form V V 2 := fun _↦A.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ P)

theorem A_eval (u v:P) : A ![u,v]=u.1*v.2-v.1*u.2 := by
  unfold A
  rw [actualRadialAlternatize_one_eval]
  rfl

theorem dB_eq (y:P) : extDeriv (bLin:P→A₁) y=A := by
  change alternatizeUncurryFin (fderiv ℝ (bLin:P→A₁) y)=alternatizeUncurryFin bLin
  rw [bLin.hasFDerivAt.fderiv]

def actualIdentity : PartialDiffeomorph Iᵥ Iᵥ V V ∞ :=
  (Diffeomorph.refl Iᵥ V ∞).toPartialDiffeomorph

theorem raw_literal_partialInverse_readout_eval :
    Form.eval₁ (Form.pullback (E:=V) (actualMarkedChartTransverseReadout actualIdentity)
      (show Form P P 1 from bLin)) (59,2,17) (70,9,3)=6 := by
  rw [actualMarkedChart_pullbackOneForm_eval actualIdentity _ _ (mem_univ _)]
  have h : (mfderiv Iᵥ Iᵥ (actualIdentity.symm:V→V) (59,2,17):V→L[ℝ]V)=
      ContinuousLinearMap.id ℝ V := mfderiv_id
  rw [h]
  change (2:ℝ)*3=6
  norm_num

theorem raw_true_ambient_exterior_and_all_angular_zero :
    ∃a:Form V V 1,
      (∀t:ℝ,a (t,0)=0) ∧
      Form.eval₂ (Form.exteriorDerivative a) (9,0) (123,1,0) (-9,0,1)=1 := by
  have hModel : ∀t:ℝ,∀y∈Metric.ball (0:P) 1,∀u v:V,
      Form.eval₂ (Form.pullback (E:=V) (actualIdentity:V→V) T) (t,y) u v=
        extDeriv (bLin:P→A₁) y ![u.2,v.2] := by
    intro t y _ u v
    have h : (mfderiv Iᵥ Iᵥ (actualIdentity:V→V) (t,y):V→L[ℝ]V)=ContinuousLinearMap.id ℝ V :=
      mfderiv_id
    change T (t,y) ((mfderiv Iᵥ Iᵥ (actualIdentity:V→V) (t,y)) ∘ ![u,v])=_
    rw [h,dB_eq]
    have hv : (@Prod.snd ℝ P) ∘ (ContinuousLinearMap.id ℝ V ∘ ![u,v])=![u.2,v.2] := by
      funext i
      fin_cases i <;> rfl
    exact congrArg A hv
  obtain ⟨s,hs,_,_,a,hCenter,_,_,hExt⟩ := exists_actualMarkedAmbientExactPrimitive actualIdentity T
    (bLin:P→A₁) 1 (by norm_num) bLin.contDiff.contDiffOn (by simp) (fun _ _ _↦mem_univ _) hModel
  have hD := hExt (9,0) (hCenter 9).1
  refine ⟨a,fun t↦(hCenter t).2,?_⟩
  change Form.exteriorDerivative a (9,0) ![(123,1,0),(-9,0,1)]=1
  rw [hD]
  change A ((ContinuousLinearMap.snd ℝ ℝ P) ∘ ![((123,1,0):V),(-9,0,1)])=1
  have hv : ((ContinuousLinearMap.snd ℝ ℝ P) ∘ ![((123,1,0):V),(-9,0,1)])= ![((1,0):P),(0,1)] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg A hv).trans (by rw [A_eval]; norm_num)

#print axioms exists_actualSmoothExtensionOnSmallerBall
#print axioms actualMarkedChartTransverseReadout_smooth
#print axioms actualMarkedChartTransverseReadout_deriv
#print axioms actualMarkedChart_native_rightInverse
#print axioms actualMarkedChart_pullbackOneForm_eval
#print axioms actualPullbackSmooth_inChart_onOpen
#print axioms exists_actualMarkedAmbientExactPrimitive
#print axioms exists_actualOriginalBookAmbientPrimitive
#print axioms actualNativePrimitive_basicOn_of_invariantReadout
#print axioms raw_literal_partialInverse_readout_eval
#print axioms raw_true_ambient_exterior_and_all_angular_zero

end RawActualOriginalBookAmbientPrimitive
