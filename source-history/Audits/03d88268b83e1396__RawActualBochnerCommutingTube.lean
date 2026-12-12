import CannasHarness.Chapter28ActualCommutingComplementOrbitTube
import CannasHarness.Chapter29StandardCircleProductManifold
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace RawActualBochnerCommutingTube
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualCommutingComplementOrbitTube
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

/-- Literal nontrivial H and L actions, a genuine full original
orbit, actual Haar/Bochner selection and an actual smooth inverse.
This test concerns the ordinary chart, not a symplectic 3-manifold. -/
theorem raw_two_circle_actual_bochnertube :
    ∃ (W : Submodule ℝ E)(c : OpenPartialHomeomorph M E)
      (C : PartialDiffeomorph (𝓘(ℝ,D).prod 𝓘(ℝ,W)) IM (G×actualBochnerSliceOpen W c) M ∞),
      (∀ g : G,(g,(0:ℂ))∈C.target) := by
  have hComm (h l : G) (x : M) : rawHAction.action h (rawLAction.action l x)=
      rawLAction.action l (rawHAction.action h x) := rfl
  have hInj : Injective (fun l : G↦rawLAction.action l rawPoint) := by
    intro a b h
    exact congrArg Prod.fst ((rawL_orbit_value a).symm.trans (h.trans (rawL_orbit_value b)))
  have hD : Injective (mfderiv IG IM (fun l : G↦rawLAction.action l rawPoint) 1 : D→L[ℝ]E) := by
    rw [rawL_orbit_native_inl]
    intro u v e
    exact congrArg Prod.fst e
  obtain ⟨W,c,hz,_hCompl,hCenter,_hEquiv,V,C,_hV,hzV,_hSource,hT,_hF,_hI⟩ :=
    exists_actualNativeCommutingComplementOrbitTube rawHAction rawLAction rawPoint rawH_fixed hComm hInj hD
  let z : actualBochnerSliceOpen W c := ⟨(0:W),hz⟩
  refine ⟨W,c,C,?_⟩
  intro g
  have hZ : z∈V := hzV
  rw [hT]
  refine ⟨(g,z),⟨mem_univ _,hZ⟩,?_⟩
  have hpz : actualBochnerSliceMap W c z=rawPoint := hCenter
  exact (congrArg (rawLAction.action g) hpz).trans (rawL_orbit_value g)

end RawActualBochnerCommutingTube

#print axioms CannasHarness.Chapter28ActualCenteredBochnerNativeJet.actualWindowChart_symm_native_mfderiv_zero
#print axioms CannasHarness.Chapter28ActualCenteredBochnerNativeJet.actualBochnerInverse_native_mfderiv_zero
#print axioms CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice.actualBochnerSliceMap_native_jet
#print axioms CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice.exists_actualBochnerInvariantTransverseSlice
#print axioms CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange.actualHaarFixedProjection_precompose
#print axioms CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange.exists_actualHaarComplement_to_fixed_submodule
#print axioms CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange.actualFixedOrbitRange_le_fixedTangent
#print axioms CannasHarness.Chapter28ActualCommutingComplementOrbitTube.exists_actualNativeCommutingComplementOrbitTube
#print axioms RawActualBochnerCommutingTube.rawL_orbit_native_inl
#print axioms RawActualBochnerCommutingTube.raw_two_circle_actual_bochnertube
