import CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
import Mathlib.LinearAlgebra.Prod
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace RawActualInvariantBochnerTube
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
open CannasHarness.Chapter28CompactFixedTangentAverage
abbrev G := Unit→Circle
abbrev D := CircleProductModel Unit
abbrev E := D × ℂ
abbrev M := G × ℂ
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,D).prod 𝓘(ℝ,ℂ)
local instance rawCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace Unit
local instance rawCircleLie : LieGroup IG ∞ G := standardCircleProductLieGroup Unit
local instance rawProductCharts : ChartedSpace E M := prodChartedSpace D G ℂ ℂ
local instance rawProductManifold : IsManifold IM ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IG) (I':=𝓘(ℝ,ℂ)) G ℂ

def rawPoint : M := (1,0)
def rawProjectionAngle (a : G) : ℂ := a ()

theorem rawProjectionAngle_smooth : ContMDiff IG 𝓘(ℝ,ℂ) ∞ rawProjectionAngle :=
  (contDiff_apply ℝ ℂ ()).contMDiff.comp (standardCircleProduct_complex_coe_contMDiff Unit)

/-- The stabilizer circle genuinely rotates the complex transverse
direction and fixes the entire original complementary circle at z=0. -/
def rawHAction : SmoothAction D G E M where
  action h x := (x.1,rawProjectionAngle h*x.2)
  one x := Prod.ext rfl (by simp [rawProjectionAngle])
  mul g h x := Prod.ext rfl (by
    change rawProjectionAngle (g*h)*x.2=rawProjectionAngle g*(rawProjectionAngle h*x.2)
    simp [rawProjectionAngle,mul_assoc])
  smooth := by
    rw [modelWithCornersSelf_prod]
    have hm₀ : ContDiff ℝ ∞ (fun z : ℂ × ℂ↦z.1*z.2) := contDiff_fst.mul contDiff_snd
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (hm₀.contMDiff.comp ((rawProjectionAngle_smooth.comp contMDiff_fst).prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))

/-- The separate complementary circle really translates the first
coordinate, not the same circle action as the stabilizer. -/
def rawLAction : SmoothAction D G E M where
  action l x := (l*x.1,x.2)
  one x := Prod.ext (one_mul x.1) rfl
  mul l m x := Prod.ext (mul_assoc l m x.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_fst.mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

theorem rawH_fixed (g : G) : rawHAction.action g rawPoint=rawPoint :=
  Prod.ext rfl (mul_zero _)

theorem rawL_orbit_value (g : G) : rawLAction.action g rawPoint=(g,(0:ℂ)) :=
  Prod.ext (mul_one _) rfl

/-- The chosen original complementary orbit really has injective
native differential; it is not inferred just from one scalar path. -/
theorem rawL_orbit_native_inl :
    (mfderiv IG IM (fun g : G↦rawLAction.action g rawPoint) 1 : D→L[ℝ]E)=
      ContinuousLinearMap.inl ℝ D ℂ := by
  have he : (fun g : G↦rawLAction.action g rawPoint)=fun g : G↦(g,(0:ℂ)) := funext rawL_orbit_value
  let Q (f : G→M) : D→L[ℝ]E := mfderiv IG IM f 1
  refine (congrArg Q he).trans ?_
  change (mfderiv IG IM (fun g : G↦(g,(0:ℂ))) 1 : D→L[ℝ]E)=_
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prod_left


def rawW : Submodule ℝ E := (LinearMap.fst ℝ D ℂ).ker

theorem rawW_complement :
    let J : D→L[ℝ]E := mfderiv IG IM (fun g : G↦rawLAction.action g rawPoint) 1
    IsCompl J.toLinearMap.range rawW := by
  change IsCompl ((show D→L[ℝ]E from mfderiv IG IM _ (1:G)).toLinearMap.range) rawW
  rw [rawL_orbit_native_inl]
  change IsCompl (LinearMap.inl ℝ D ℂ).range (LinearMap.fst ℝ D ℂ).ker
  rw [←LinearMap.range_inr]
  exact LinearMap.isCompl_range_inl_inr

theorem rawW_invariant (h : G)(w : rawW) :
    fixedTangentRepresentation rawHAction rawPoint rawH_fixed h w.val∈rawW := by
  let f : M→M := rawHAction.action h
  let u : M→G := Prod.fst
  have hf : ContMDiff IM IM ∞ f := rawHAction.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hu : ContMDiff IM IG ∞ u := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hD := mfderiv_comp rawPoint (hu.mdifferentiableAt (x:=f rawPoint) (by simp))
    (hf.mdifferentiableAt (x:=rawPoint) (by simp))
  have huD (x : M) : (mfderiv IM IG u x : E→L[ℝ]D)=ContinuousLinearMap.fst ℝ D ℂ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have e : u ∘ f=u := rfl
  let d (v : M→G) : E→L[ℝ]D := mfderiv IM IG v rawPoint
  have eD : d (u ∘ f)=d u := congrArg d e
  have hEq : (ContinuousLinearMap.fst ℝ D ℂ).comp (mfderiv IM IM f rawPoint : E→L[ℝ]E)=
      ContinuousLinearMap.fst ℝ D ℂ := by
    have hC : (mfderiv IM IG (u ∘ f) rawPoint : E→L[ℝ]D)=
        (mfderiv IM IG u (f rawPoint) : E→L[ℝ]D).comp (mfderiv IM IM f rawPoint : E→L[ℝ]E) := hD
    exact ((congrArg (fun A : E→L[ℝ]D↦A.comp (mfderiv IM IM f rawPoint : E→L[ℝ]E))
      (huD (f rawPoint))).symm.trans (hC.symm.trans (eD.trans (huD rawPoint))))
  have hw := congrArg (fun A : E→L[ℝ]D↦A w.val) hEq
  have h0 : (ContinuousLinearMap.fst ℝ D ℂ) w.val=0 := w.property
  change (ContinuousLinearMap.fst ℝ D ℂ) ((mfderiv IM IM f rawPoint : E→L[ℝ]E) w.val)=0
  exact hw.trans h0

/-- The actual translation and rotation actions give the full doubly
equivariant original chart on the PRESCRIBED complex transverse
subspace. The raw answer requires no orbit derivative rank premise. -/
theorem raw_stock_rotation_translation_invariant :
    ActualPrescribedBochnerOrbitTube rawHAction rawLAction rawPoint rawH_fixed rawW := by
  have hComm (h l : G) (x : M) :
      rawHAction.action h (rawLAction.action l x)=rawLAction.action l (rawHAction.action h x) := rfl
  have hInj : Injective (fun l : G↦rawLAction.action l rawPoint) := by
    intro a b h
    exact congrArg Prod.fst ((rawL_orbit_value a).symm.trans (h.trans (rawL_orbit_value b)))
  exact exists_actualStockPrescribedBochnerOrbitTube (K:=Unit) rawHAction rawPoint rawH_fixed rawW
    rawLAction hComm hInj rawW_complement rawW_invariant

end RawActualInvariantBochnerTube

#print axioms CannasHarness.Chapter28ActualBochnerParameterAction.actualBochnerParameterMulAction
#print axioms CannasHarness.Chapter28ActualBochnerParameterAction.actualBochnerParameter_slice_equivariant
#print axioms CannasHarness.Chapter28ActualBochnerParameterAction.actualBochnerParameter_joint_continuous
#print axioms CannasHarness.Chapter28ActualBochnerInvariantOrbitTube.exists_actualBochnerInvariantOrbitTube_restriction
#print axioms CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube.exists_actualPrescribedBochnerOrbitTube
#print axioms CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube.exists_actualStockPrescribedBochnerOrbitTube
#print axioms RawActualInvariantBochnerTube.rawW_invariant
#print axioms RawActualInvariantBochnerTube.raw_stock_rotation_translation_invariant
