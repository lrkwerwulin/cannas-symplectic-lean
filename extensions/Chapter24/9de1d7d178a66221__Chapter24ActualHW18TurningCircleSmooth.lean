import CannasHarness.Chapter24ActualHW18TurningCircle
import Mathlib.Geometry.Manifold.Algebra.Structures

/-! The same normalization is smooth up to and through both turning
points; its ambient left inverse detects every actual tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local notation "IC" => 𝓡 1
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JC" => 𝓘(ℝ,ℂ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

namespace ActualSphericalTurningBand

variable {j h : ℝ} (D : ActualSphericalTurningBand j h)

theorem positiveFactor_smooth : ContMDiff JR JR ∞ (fun z : AxialHeightDomain => D.positiveFactor z.val) := by
  intro z
  apply contMDiffAt_subtype_iff.2
  have h : ContDiff ℝ ∞ (fun x : ℝ => 2*(D.extraRoot-x)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact (h.contDiffAt.sqrt (mul_pos (by norm_num) (D.third_minus_pos z)).ne').contMDiffAt

theorem circleHeight_smooth : ContMDiff IC JR ∞ D.circleHeight := by
  have h : ContMDiff IC JR ∞ (fun g : Circle => (g : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere : ContMDiff IC JC ∞ (fun g : Circle => (g : ℂ)))
  exact contMDiff_const.add (contMDiff_const.mul h)

theorem circleHeightPoint_smooth : ContMDiff IC JR ∞ D.circleHeightPoint := by
  apply (ContMDiff.subtypeVal_comp_iff AxialHeightDomain _).1
  exact D.circleHeight_smooth

theorem circleMomentum_smooth : ContMDiff IC JR ∞ D.circleMomentum := by
  have hi : ContMDiff IC JR ∞ (fun g : Circle => (g : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp
      (contMDiff_coe_sphere : ContMDiff IC JC ∞ (fun g : Circle => (g : ℂ)))
  have hF := D.positiveFactor_smooth.comp D.circleHeightPoint_smooth
  have hd : ContMDiff IC JR ∞ (fun g : Circle => 1-D.circleHeight g^2) :=
    contMDiff_const.sub (D.circleHeight_smooth.pow 2)
  exact ((contMDiff_const.mul hF).mul hi).div₀ hd
    (fun g => (axialRadicand_positive (D.circleHeightPoint g)).ne')

theorem circlePlane_smooth : ContMDiff IC JP ∞ D.circlePlane :=
  D.circleHeightPoint_smooth.prodMk D.circleMomentum_smooth

theorem normal_smooth : ContMDiff JP JC ∞ D.normal := by
  have hz : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => p.1.val) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have hx : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => D.normalRe p.1.val) :=
    (hz.sub contMDiff_const).div_const D.radius
  have hF := D.positiveFactor_smooth.comp
    (contMDiff_fst : ContMDiff JP JR ∞ (Prod.fst : AxialHeightDomain × ℝ → AxialHeightDomain))
  have hn : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => (1-p.1.val^2)*p.2) :=
    (contMDiff_const.sub (hz.pow 2)).mul contMDiff_snd
  have hy : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => D.normalIm p.1.val p.2) :=
    hn.div₀ (contMDiff_const.mul hF)
      (fun p => mul_ne_zero D.radius_pos.ne' (D.positiveFactor_pos p.1).ne')
  let E : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have hE : ContMDiff JP JC ∞ E := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact Complex.equivRealProdCLM.symm.contDiff.contMDiff
  change ContMDiff JP JC ∞ (E ∘ (fun p : AxialHeightDomain × ℝ => (D.normalRe p.1.val,D.normalIm p.1.val p.2)))
  exact hE.comp (hx.prodMk hy)

def circleEnergyHomeomorph : Circle ≃ₜ ActualReducedHeightEnergyLevel j h where
  toFun := D.circleToEnergy
  invFun := D.energyToCircle
  left_inv := D.circleToEnergy_left
  right_inv := D.circleToEnergy_right
  continuous_toFun := D.circlePlane_smooth.continuous.subtype_mk D.circlePlane_energy
  continuous_invFun :=
    continuous_induced_rng.2 (D.normal_smooth.continuous.comp continuous_subtype_val)

theorem circlePlane_mfderiv_injective (g : Circle) :
    Injective (mfderiv IC JP D.circlePlane g) := by
  have he : D.normal ∘ D.circlePlane = ((↑) : Circle → ℂ) :=
    funext D.normal_circlePlane
  have hd := mfderiv_comp g
    (D.normal_smooth.contMDiffAt.mdifferentiableAt (by simp) :
      MDifferentiableAt JP JC D.normal (D.circlePlane g))
    (D.circlePlane_smooth.contMDiffAt.mdifferentiableAt (by simp) :
      MDifferentiableAt IC JP D.circlePlane g)
  rw [he] at hd
  intro a b hab
  apply mfderiv_coe_sphere_injective (n := 1) g
  have hx (x : EuclideanSpace ℝ (Fin 1)) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ => L x) hd
  exact (hx a).trans ((congrArg (fun x => mfderiv JP JC D.normal (D.circlePlane g) x) hab).trans (hx b).symm)

end ActualSphericalTurningBand

#print axioms ActualSphericalTurningBand.circlePlane_smooth
#print axioms ActualSphericalTurningBand.normal_smooth
#print axioms ActualSphericalTurningBand.circleEnergyHomeomorph
#print axioms ActualSphericalTurningBand.circlePlane_mfderiv_injective
end CannasHarness.Smooth.Ch24HW18
