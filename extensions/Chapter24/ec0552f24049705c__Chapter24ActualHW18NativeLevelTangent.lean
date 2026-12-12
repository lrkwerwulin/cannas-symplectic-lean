import CannasHarness.Chapter24ActualHW18LevelCanonicalReduction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual nonzero momentum level coordinates detect the full embedded
regular-level tangent subspace, not just a subspace of test directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Bundle Function Module
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance ch24ActualLevelTangentFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))

theorem actualLevelCoordinateParameter_momentum (j : ℝ) (q : PendulumLevelCoordinates) :
    nativeAngularMomentum (actualLevelCoordinateParameter j q) = j :=
  (nativeAngularMomentum_turn _ _).trans (meridianCotangentPoint_J _ _ _)

theorem actualLevelCoordinateParameter_mfderiv_injective {j : ℝ} (hj : j ≠ 0)
    (q : PendulumLevelCoordinates) :
    Injective (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from
      mfderiv JC PhaseI (actualLevelCoordinateParameter j) q) := by
  let p : PendulumAngularCoordinates := (0,q.2)
  let F := actualLevelCoordinateParameter j
  let A := angularLevelCover q.1
  let D : PendulumAngularModel →L[ℝ] PendulumLevelModel := mfderiv JT JC A p
  let L : PendulumLevelModel →L[ℝ] PendulumPhaseModel := mfderiv JC PhaseI F q
  let M : PendulumAngularModel →L[ℝ] PendulumPhaseModel := mfderiv JT PhaseI (angularMeridianPhase q.1 j) p
  have hq : A p = q := angularLevelCover_start q
  have hc : M = L.comp D := by
    have hf : MDifferentiableAt JC PhaseI F q :=
      (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
    have ha : MDifferentiableAt JT JC A p :=
      (angularLevelCover_smooth q.1).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp_of_eq (x := p) (y := q) hf ha hq
    change M = (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC PhaseI F (A p)).comp D at h
    have hr : (show PendulumLevelModel →L[ℝ] PendulumPhaseModel from mfderiv JC PhaseI F (A p)) = L := by
      unfold L
      rw [hq]
    rwa [hr] at h
  have hz (u : PendulumLevelModel) (hu : L u = 0) : u = 0 := by
    have h0 (w : PendulumPhaseModel) :
        Form.eval₂ nativeSphericalPendulumCanonical (F q) 0 w = 0 :=
      (nativeSphericalPendulumCanonical (F q)).map_coord_zero (0 : Fin 2) rfl
    have h₁ := actualPendulumLevel_canonical_from_reduced j q u (0,(0,1))
    have h₂ := actualPendulumLevel_canonical_from_reduced j q u (0,(1,0))
    change Form.eval₂ nativeSphericalPendulumCanonical (F q) (L u) (L (0,(0,1))) =
      u.2.1*1-0*u.2.2 at h₁
    change Form.eval₂ nativeSphericalPendulumCanonical (F q) (L u) (L (0,(1,0))) =
      u.2.1*0-1*u.2.2 at h₂
    rw [hu,h0] at h₁ h₂
    have htail : u.2 = 0 := Prod.ext (by change u.2.1 = 0; linarith) (by change u.2.2 = 0; linarith)
    obtain ⟨a,ha⟩ := angularLevelCover_mfderiv_surjective q u
    change D a = u at ha
    have htaila : a.2 = 0 := (angularLevelCover_mfderiv_snd q a).symm.trans
      ((congrArg Prod.snd ha).trans htail)
    have hMa : M a = 0 := by rw [hc,ContinuousLinearMap.comp_apply,ha,hu]
    have hLambda := actualAngularMeridianPullbackTautological q.1 j p a
    change nativePendulumTautological (angularMeridianPhase q.1 j p) (M a) =
      j*a.1 + p.2.2*a.2.1 at hLambda
    rw [hMa,map_zero,htaila] at hLambda
    change 0 = j*a.1 + p.2.2*(0 : ℝ) at hLambda
    have hJ : j*a.1 = 0 := by simpa only [mul_zero,add_zero] using hLambda.symm
    have hfirst : a.1 = 0 := (mul_eq_zero.mp hJ).resolve_left hj
    have hall : a = 0 := Prod.ext hfirst htaila
    rw [hall,map_zero] at ha
    exact ha.symm
  intro v w h
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub,h,sub_self]

theorem actualLevelCoordinateParameter_ker_tangent {j : ℝ} (hj : j ≠ 0)
    (q : PendulumLevelCoordinates) :
    let L : PendulumLevelModel →L[ℝ] PendulumPhaseModel :=
      mfderiv JC PhaseI (actualLevelCoordinateParameter j) q
    let D : PendulumPhaseModel →L[ℝ] ℝ :=
      mfderiv PhaseI JR nativeAngularMomentum (actualLevelCoordinateParameter j q)
    LinearMap.range L.toLinearMap = LinearMap.ker D.toLinearMap := by
  let F := actualLevelCoordinateParameter j
  let L : PendulumLevelModel →L[ℝ] PendulumPhaseModel := mfderiv JC PhaseI F q
  let D : PendulumPhaseModel →L[ℝ] ℝ := mfderiv PhaseI JR nativeAngularMomentum (F q)
  change LinearMap.range L.toLinearMap = LinearMap.ker D.toLinearMap
  have hF : MDifferentiableAt JC PhaseI F q :=
    (actualLevelCoordinateParameter_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  have hD : MDifferentiableAt PhaseI JR nativeAngularMomentum (F q) :=
    nativeAngularMomentum_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have he : nativeAngularMomentum ∘ F = fun _ => j := funext (actualLevelCoordinateParameter_momentum j)
  have h := mfderiv_comp q hD hF
  rw [he,mfderiv_const] at h
  have hDL : D.comp L = 0 := h.symm
  have hle : LinearMap.range L.toLinearMap ≤ LinearMap.ker D.toLinearMap := by
    rintro x ⟨v,rfl⟩
    exact congrArg (fun N : PendulumLevelModel →L[ℝ] ℝ => N v) hDL
  let E : Module.Dual ℝ Model ≃ₗ[ℝ] DualModel := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ DualModel := E.finiteDimensional
  have hNative : finrank ℝ PendulumPhaseModel = 4 := by
    change finrank ℝ (Model × DualModel) = 4
    rw [Module.finrank_prod,← E.finrank_eq]
    simp [Model]
  have hLevel : finrank ℝ PendulumLevelModel = 3 := by simp [PendulumLevelModel,Module.finrank_prod]
  have hInj : Injective L.toLinearMap := actualLevelCoordinateParameter_mfderiv_injective hj q
  have hRk : finrank ℝ (LinearMap.range L.toLinearMap) = 3 :=
    (LinearEquiv.ofInjective L.toLinearMap hInj).finrank_eq.symm.trans hLevel
  have hSurj : Surjective D.toLinearMap :=
    nativeAngularMomentum_derivative_surjective_of_ne_zero (F q)
      (by rw [actualLevelCoordinateParameter_momentum]; exact hj)
  have hNul := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_self,hNative] at hNul
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [hRk]
  omega

#print axioms actualLevelCoordinateParameter_momentum
#print axioms actualLevelCoordinateParameter_mfderiv_injective
#print axioms actualLevelCoordinateParameter_ker_tangent
end CannasHarness.Smooth.Ch24HW18
