import CannasHarness.CodexAIGCChapter30DHTest
import CannasHarness.CodexAIGCChapter30SphereLiouville
import CannasHarness.CodexAIGCToric

/-! §30.1 PDF199:b005,b009: the trivial action of the genuine circle
on the native compact round sphere has proper constant moment. With a
nonzero Liouville carrier its measure cannot satisfy the printed density. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum

local instance dhCircleSmoothGroup : LieGroup (𝓡 1) ∞ Circle :=
  LieGroup.of_le (n := (⊤ : WithTop ℕ∞)) le_top

def sphereTrivialCircleAction : SmoothAction (RealCoordinates 1) Circle (RealCoordinates 2) Sphere where
  action := fun _ => id
  one _ := rfl
  mul _ _ _ := rfl
  smooth := contMDiff_snd

theorem sphereTrivialCircleAction_symplectic :
    sphereTrivialCircleAction.IsSymplectic sphereRoundSymplectic := by
  intro g
  change Form.pullback id sphereRoundSymplectic.form = sphereRoundSymplectic.form
  funext p
  change (sphereRoundSymplectic.form p).compContinuousLinearMap
    (mfderiv (𝓡 2) (𝓡 2) id p) = sphereRoundSymplectic.form p
  rw [mfderiv_id]
  rfl

theorem sphereTrivialCircleAction_not_effective :
    ¬ sphereTrivialCircleAction.IsEffective := by
  intro h
  let g : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have he : g = 1 := h g (fun _ => rfl)
  have h' : (-1 : ℂ) = 1 := congrArg Subtype.val he
  norm_num at h'

def sphereTrivialMoment (_ : Sphere) : RealCoordinates 1 →L[ℝ] ℝ := 0

theorem sphereTrivialMoment_isMomentMap :
    IsMomentMap sphereTrivialCircleAction sphereRoundSymplectic sphereTrivialMoment := by
  refine ⟨contMDiff_const,?_,fun _ _ _ => by simp [sphereTrivialMoment]⟩
  intro X p v
  unfold sphereTrivialMoment SmoothAction.fundamental
  change mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun _ : Sphere => (0:ℝ)) p v =
    Form.eval₂ sphereRoundSymplectic.form p
      (mfderiv (𝓡 1) (𝓡 2) (fun _ : Circle => p) 1 X) v
  simp only [mfderiv_const,zero_apply]
  unfold Form.eval₂
  exact (ContinuousAlternatingMap.map_coord_zero (sphereRoundSymplectic.form p)
    (i := (0 : Fin 2)) (by rfl : (![0,v] : Fin 2 → RealCoordinates 2) 0 = 0)).symm

theorem sphereTrivialMoment_coordinates :
    (fun p => euclideanDualCoordinates (sphereTrivialMoment p)) =
      (fun _ : Sphere => (0 : RealCoordinates 1)) := by
  funext p
  ext i
  rfl

theorem sphereTrivialMoment_proper :
    IsProperMap (fun p => euclideanDualCoordinates (sphereTrivialMoment p)) := by
  rw [sphereTrivialMoment_coordinates]
  exact isProperMap_const 0

theorem not_printed_DH_for_trivial_roundSphere (η : RoundSphereLiouville)
    (hη : η.measure univ ≠ 0) :
    ¬ duistermaatHeckmanPolynomialStatement (n := 1) (m := 1) sphereTrivialCircleAction
      sphereRoundSymplectic η sphereTrivialMoment := by
  intro h
  obtain ⟨f,_,_,hf,_⟩ := h sphereTrivialCircleAction_symplectic sphereTrivialMoment_isMomentMap
    sphereTrivialMoment_proper
  have hbad := (dh_proper_const_has_no_density η hη (0 : RealCoordinates 1)).2
  exact hbad ⟨f,by simpa only [sphereTrivialMoment_coordinates] using hf⟩

#print axioms sphereTrivialCircleAction_not_effective
#print axioms sphereTrivialMoment_isMomentMap
#print axioms sphereTrivialMoment_proper
#print axioms not_printed_DH_for_trivial_roundSphere
end CannasHarness.Smooth.Ch21SphereRotation
