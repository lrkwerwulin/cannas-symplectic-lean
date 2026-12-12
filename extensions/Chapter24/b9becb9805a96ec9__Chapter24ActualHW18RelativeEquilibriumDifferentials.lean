import CannasHarness.Chapter24ActualHW18UniqueReducedEquilibrium
import CannasHarness.Chapter24ActualHW18OriginalTrajectoryLocalCoordinates

/-! Native differential characterization of the horizontal curves
needed by Exercise 8, on the genuine nonzero level. No assertion about
the two polar fibres or the full scope of Exercise 4 is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

local instance relativeEqDifferentialFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)

theorem nativeAngularMomentum_contMDiff_native :
    ContMDiff IP JR ∞ nativeAngularMomentum := by
  rw [pendulumPhaseModel_withCorners]
  exact nativeAngularMomentum_smooth

theorem varyingMomentumAngle_native_differentials (g : Circle) (p : PendulumVaryingCoordinates) :
    let F := varyingMomentumAngle g
    let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
    (show PendulumPhaseModel →L[ℝ] ℝ from mfderiv IP JR actualSphericalPendulumEnergy (F p)).comp L =
      sphericalVaryingDifferential (includeVaryingCoordinates p) ∧
    (show PendulumPhaseModel →L[ℝ] ℝ from mfderiv IP JR nativeAngularMomentum (F p)).comp L =
      ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ := by
  let F := varyingMomentumAngle g
  have hF : MDifferentiableAt JF IP F p :=
    (varyingMomentumAngle_smooth_native g).contMDiffAt.mdifferentiableAt (by simp)
  have hH := actualSphericalPendulumEnergy_mdifferentiableAt_angle g p
  have hJ : MDifferentiableAt IP JR nativeAngularMomentum (F p) :=
    nativeAngularMomentum_contMDiff_native.contMDiffAt.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp p hH hF
  have h2 := mfderiv_comp p hJ hF
  refine ⟨h1.symm.trans (varyingMomentumAngle_energy_mfderiv g p).mfderiv,?_⟩
  have hEq : nativeAngularMomentum ∘ F = (Prod.snd : PendulumVaryingCoordinates → ℝ) :=
    funext (varyingMomentumAngle_momentum g)
  rw [hEq] at h2
  have hD : (mfderiv JF JR (Prod.snd : PendulumVaryingCoordinates → ℝ) p :
      PendulumVaryingModel →L[ℝ] ℝ) = ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ := by
    rw [pendulumVaryingModel_withCorners]
    exact mfderiv_snd
  exact h2.symm.trans hD

def IsActualSphericalPendulumMomentumVector (q : Phase) (v : PendulumPhaseModel) : Prop :=
  MDifferentiableAt IP JR nativeAngularMomentum q ∧
  ∀ w : PendulumPhaseModel, Form.eval₂ nativeSphericalPendulumCanonical q v w =
    mfderiv IP JR nativeAngularMomentum q w

def nativePendulumUnitAngleVector : PendulumVaryingModel := ((1,(0,0)),0)

theorem varyingMomentumAngle_momentumHamiltonian (g : Circle) (p : PendulumVaryingCoordinates) :
    IsActualSphericalPendulumMomentumVector (varyingMomentumAngle g p)
      (mfderiv JF IP (varyingMomentumAngle g) p nativePendulumUnitAngleVector) := by
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  let DJ : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR nativeAngularMomentum (F p)
  have hj : MDifferentiableAt IP JR nativeAngularMomentum (F p) :=
    nativeAngularMomentum_contMDiff_native.contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hj,?_⟩
  intro w
  obtain ⟨v,hv⟩ := (varyingMomentumAngle_mfderiv_bijective g p).2 w
  change L v = w at hv
  have h := varyingMomentumAngle_pullback_canonical g p nativePendulumUnitAngleVector v
  change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L nativePendulumUnitAngleVector) (L v) =
    1*v.2-v.1.1*0+(0*v.1.2.2-v.1.2.1*0) at h
  have hJ : DJ.comp L = ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ :=
    (varyingMomentumAngle_native_differentials g p).2
  have hvJ := congrArg (fun D : PendulumVaryingModel →L[ℝ] ℝ => D v) hJ
  change DJ (L v) = v.2 at hvJ
  change Form.eval₂ nativeSphericalPendulumCanonical (F p) (L nativePendulumUnitAngleVector) w = DJ w
  rw [← hv,h,hvJ]
  ring

theorem actualRelativeEquilibrium_iff_dH_eq_smul_dJ {j : ℝ} (hj : j ≠ 0) (q : MomentumLevel j) (a : ℝ) :
    (mfderiv IP JR actualSphericalPendulumEnergy q.val = a • mfderiv IP JR nativeAngularMomentum q.val) ↔
      a = sphericalAngularSpeed j (actualPendulumReducedChart hj (pendulumOrbitProjection q)).1 ∧
      IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection q) := by
  let g := (actualPendulumLevelHeightProduct hj q).1
  let p := originalLevelLocalCenter hj q
  let F := varyingMomentumAngle g
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  let DH : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR actualSphericalPendulumEnergy q.val
  let DJ : PendulumPhaseModel →L[ℝ] ℝ := mfderiv IP JR nativeAngularMomentum q.val
  let r := pendulumOrbitProjection q
  let x := actualPendulumReducedChart hj r
  let c := sphericalAngularSpeed j x.1
  let X := actualPendulumReducedHamiltonianVector hj r
  have hq : F p = q.val := originalLevelLocalCenter_value hj q
  have hX : (includeVaryingCoordinates p).1.2 = x :=
    (congrArg includeReducedCoordinates (actualPendulumLevelHeightProduct_projection hj q)).symm
  have hDH : DH.comp L = sphericalVaryingDifferential (includeVaryingCoordinates p) := by
    have h := (varyingMomentumAngle_native_differentials g p).1
    change ((mfderiv IP JR actualSphericalPendulumEnergy (F p) : PendulumPhaseModel →L[ℝ] ℝ).comp L) = _ at h
    rw [hq] at h
    exact h
  have hDJ : DJ.comp L = ContinuousLinearMap.snd ℝ PendulumAngularModel ℝ := by
    have h := (varyingMomentumAngle_native_differentials g p).2
    change ((mfderiv IP JR nativeAngularMomentum (F p) : PendulumPhaseModel →L[ℝ] ℝ).comp L) = _ at h
    rw [hq] at h
    exact h
  have heH (v : PendulumVaryingModel) :
      DH (L v) = c*v.2+(X.1*v.1.2.2-X.2*v.1.2.1) := by
    have h := congrArg (fun D : PendulumVaryingModel →L[ℝ] ℝ => D v) hDH
    change DH (L v) = sphericalVaryingDifferential (includeVaryingCoordinates p) v at h
    rw [h,sphericalVaryingDifferential_eval]
    change sphericalAngularSpeed j (includeVaryingCoordinates p).1.2.1*v.2+
      (pendulumReducedHorizontal (includeVaryingCoordinates p).1.2*v.1.2.2-
        pendulumReducedVertical j (includeVaryingCoordinates p).1.2*v.1.2.1) = _
    rw [hX]
    rfl
  have heJ (v : PendulumVaryingModel) : DJ (L v) = v.2 :=
    congrArg (fun D : PendulumVaryingModel →L[ℝ] ℝ => D v) hDJ
  change DH = a • DJ ↔ a = c ∧ X = 0
  constructor
  · intro h
    have hE (v : PendulumVaryingModel) : c*v.2+(X.1*v.1.2.2-X.2*v.1.2.1) = a*v.2 := by
      have hv := congrArg (fun D : PendulumPhaseModel →L[ℝ] ℝ => D (L v)) h
      change DH (L v) = a*DJ (L v) at hv
      rwa [heH,heJ] at hv
    have ha := hE ((0,(0,0)),1)
    have h₁ := hE ((0,(0,1)),0)
    have h₂ := hE ((0,(1,0)),0)
    change c*1+(X.1*0-X.2*0) = a*1 at ha
    change c*0+(X.1*1-X.2*0) = a*0 at h₁
    change c*0+(X.1*0-X.2*1) = a*0 at h₂
    exact ⟨by linarith,Prod.ext (by change X.1=0; linarith) (by change X.2=0; linarith)⟩
  · rintro ⟨ha,hX0⟩
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,hv⟩ := (varyingMomentumAngle_mfderiv_bijective g p).2 w
    change L v = w at hv
    change DH w = a*DJ w
    rw [← hv,heH,heJ,ha,hX0]
    change c*v.2+(0*v.1.2.2-0*v.1.2.1) = c*v.2
    ring

#print axioms varyingMomentumAngle_native_differentials
#print axioms varyingMomentumAngle_momentumHamiltonian
#print axioms actualRelativeEquilibrium_iff_dH_eq_smul_dJ
end CannasHarness.Smooth.Ch24HW18
