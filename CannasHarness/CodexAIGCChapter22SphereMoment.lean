import CannasHarness.CodexAIGCChapter21SphereFlow
import CannasHarness.CodexAIGCChapter22CircleScalar

/-! Cannas da Silva §21.4 PDF137:b009 and §22.1 PDF142:b005:
the actual round sphere action and its full normalized circle-dual moment map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch27CP1Moment Ch22CircleScalar
local notation "C" => EuclideanSpace ℝ (Fin 1)

/-- The actual smooth Circle action by axial rotations on the native sphere. -/
def sphereSmoothAction : SmoothAction C Circle Model Sphere where
  action := rotate
  one x := @one_smul Circle Sphere _ circleAction x
  mul g h x := @mul_smul Circle Sphere _ circleAction.toSemigroupAction g h x
  smooth := rotate_contMDiff

theorem sphereSmoothAction_isSymplectic : sphereSmoothAction.IsSymplectic sphereRoundSymplectic :=
  rotateDiffeomorph_symplectic

/-- The actual fundamental tangent vector for the unit angular generator
is the already verified generator of the real rotation flow. -/
theorem sphere_fundamental_eq_axial (x : Sphere) :
    sphereSmoothAction.fundamental cp1CircleGenerator x = axialGenerator x := by
  let a : Circle → Sphere := fun g ↦ rotate g x
  have ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a :=
    rotate_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have he : a ∘ Circle.exp = rotationOrbit x := funext fun t ↦ rotate_exp x t
  have hd := mfderiv_comp (0 : ℝ) (ha.mdifferentiableAt (by simp))
    ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp))
  rw [he, Circle.exp_zero] at hd
  exact (congrArg (fun L : ℝ →L[ℝ] Model ↦ L (1 : ℝ)) hd).symm

/-- The full dual-valued moment map, in the book's normalization by height. -/
def sphereMomentMap (x : Sphere) : C →L[ℝ] ℝ := scalarMoment height x

theorem sphereMomentMap_isMomentMap :
    IsMomentMap sphereSmoothAction sphereRoundSymplectic sphereMomentMap := by
  apply scalarMoment_isMomentMap sphereSmoothAction sphereRoundSymplectic height height_contMDiff
  intro p v
  rw [sphere_fundamental_eq_axial]
  exact (sphereRoundSymplectic_height p v).symm

theorem sphereMomentMap_apply_generator (x : Sphere) :
    sphereMomentMap x cp1CircleGenerator = height x :=
  scalarMoment_at_generator height x

theorem sphereSmoothAction_isHamiltonian : sphereSmoothAction.IsHamiltonian sphereRoundSymplectic :=
  ⟨sphereSmoothAction_isSymplectic, sphereMomentMap, sphereMomentMap_isMomentMap⟩

#print axioms sphereSmoothAction
#print axioms sphere_fundamental_eq_axial
#print axioms sphereMomentMap_isMomentMap
#print axioms sphereMomentMap_apply_generator
#print axioms sphereSmoothAction_isHamiltonian
end CannasHarness.Smooth.Ch21SphereRotation
