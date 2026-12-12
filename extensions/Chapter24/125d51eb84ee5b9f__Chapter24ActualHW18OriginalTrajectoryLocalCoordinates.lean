import CannasHarness.Chapter24ActualHW18QuadratureLift

/-! An arbitrary actual original trajectory on the nonzero level has
local coordinates obtained by the genuine manifold inverse. This is
a converse to the constructive lift, not an asserted lifted solution. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance originalTrajectoryLocalFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓡 1
local notation "JA" => 𝓘(ℝ,PendulumAngularModel)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

def varyingAngleLevelCoordinates (g : Circle) (p : PendulumVaryingCoordinates) :
    PendulumLevelCoordinates := (circleClock g p.1.1,p.1.2)

theorem varyingParameterAngle_smooth :
    ContMDiff JF JR ∞ (fun p : PendulumVaryingCoordinates => p.1.1) := by
  rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
  exact contMDiff_fst.comp contMDiff_fst

theorem varyingParameterPair_smooth :
    ContMDiff JF JP ∞ (fun p : PendulumVaryingCoordinates => p.1.2) := by
  rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
  exact contMDiff_snd.comp contMDiff_fst

theorem varyingAngleLevelCoordinates_smooth (g : Circle) :
    ContMDiff JF JC ∞ (varyingAngleLevelCoordinates g) :=
  ((circleClock_smooth g).comp varyingParameterAngle_smooth).prodMk varyingParameterPair_smooth

theorem varyingParameterAngle_mfderiv (p : PendulumVaryingCoordinates) :
    mfderiv JF JR (fun x : PendulumVaryingCoordinates => x.1.1) p =
      (ContinuousLinearMap.fst ℝ ℝ PendulumReducedModel).comp (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ) := by
  let f : PendulumVaryingCoordinates → PendulumAngularCoordinates := Prod.fst
  let g : PendulumAngularCoordinates → ℝ := Prod.fst
  let Df : PendulumVaryingModel →L[ℝ] PendulumAngularModel := mfderiv JF JA f p
  let Dg : PendulumAngularModel →L[ℝ] ℝ := mfderiv JA JR g p.1
  have hf : MDifferentiableAt JF JA f p := by
    rw [pendulumVaryingModel_withCorners]
    exact mdifferentiableAt_fst
  have hg : MDifferentiableAt JA JR g p.1 := by
    rw [pendulumAngularModel_withCorners]
    exact mdifferentiableAt_fst
  have hDf : Df = ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ := by
    unfold Df
    rw [pendulumVaryingModel_withCorners]
    exact mfderiv_fst
  have hDg : Dg = ContinuousLinearMap.fst ℝ ℝ PendulumReducedModel := by
    unfold Dg
    rw [pendulumAngularModel_withCorners]
    exact mfderiv_fst
  have h : (mfderiv JF JR (g ∘ f) p : PendulumVaryingModel →L[ℝ] ℝ) = Dg.comp Df :=
    mfderiv_comp p hg hf
  rw [hDf,hDg] at h
  exact h

theorem varyingParameterPair_mfderiv (p : PendulumVaryingCoordinates) :
    mfderiv JF JP (fun x : PendulumVaryingCoordinates => x.1.2) p =
      (ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel).comp (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ) := by
  let f : PendulumVaryingCoordinates → PendulumAngularCoordinates := Prod.fst
  let g : PendulumAngularCoordinates → PendulumReducedCoordinates := Prod.snd
  let Df : PendulumVaryingModel →L[ℝ] PendulumAngularModel := mfderiv JF JA f p
  let Dg : PendulumAngularModel →L[ℝ] PendulumReducedModel := mfderiv JA JP g p.1
  have hf : MDifferentiableAt JF JA f p := by
    rw [pendulumVaryingModel_withCorners]
    exact mdifferentiableAt_fst
  have hg : MDifferentiableAt JA JP g p.1 := by
    rw [pendulumAngularModel_withCorners]
    exact mdifferentiableAt_snd
  have hDf : Df = ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ := by
    unfold Df
    rw [pendulumVaryingModel_withCorners]
    exact mfderiv_fst
  have hDg : Dg = ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel := by
    unfold Dg
    rw [pendulumAngularModel_withCorners]
    exact mfderiv_snd
  have h : (mfderiv JF JP (g ∘ f) p : PendulumVaryingModel →L[ℝ] PendulumReducedModel) = Dg.comp Df :=
    mfderiv_comp p hg hf
  rw [hDf,hDg] at h
  exact h

def originalLevelLocalCenter {j : ℝ} (hj : j ≠ 0) (q : MomentumLevel j) : PendulumVaryingCoordinates :=
  ((0,(actualPendulumLevelHeightProduct hj q).2),j)

theorem originalLevelLocalCenter_value {j : ℝ} (hj : j ≠ 0) (q : MomentumLevel j) :
    varyingMomentumAngle (actualPendulumLevelHeightProduct hj q).1 (originalLevelLocalCenter hj q) = q.val := by
  let e := actualPendulumLevelHeightProduct hj
  change actualLevelCoordinateParameter j (Circle.exp 0*(e q).1,(e q).2) = q.val
  rw [Circle.exp_zero,one_mul,Prod.mk.eta,← actualPendulumLevelHeightProduct_inverse hj,
    (actualPendulumLevelHeightProduct hj).symm_apply_apply]

theorem actualOriginalTrajectory_localCoordinates {j : ℝ} (hj : j ≠ 0)
    (η : ℝ → MomentumLevel j) {U : Set ℝ}
    (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t : ℝ} (ht : t ∈ U) :
    let g := (actualPendulumLevelHeightProduct hj (η t)).1
    let p := originalLevelLocalCenter hj (η t)
    ∃ Q : ℝ → PendulumVaryingCoordinates, Q t = p ∧
      (fun s => actualPendulumLevelHeightProduct hj (η s)) =ᶠ[𝓝 t] (varyingAngleLevelCoordinates g ∘ Q) ∧
      MDifferentiableAt JR JF Q t ∧
      mfderiv JR JF Q t (1 : ℝ) = sphericalVaryingHamiltonianVector (includeVaryingCoordinates p) := by
  let g := (actualPendulumLevelHeightProduct hj (η t)).1
  let p := originalLevelLocalCenter hj (η t)
  let F := varyingMomentumAngle g
  let Z : ℝ → Phase := fun s => (η s).val
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F p
  have hStart : F p = Z t := originalLevelLocalCenter_value hj (η t)
  let hLocal := varyingMomentumAngle_localDiffeomorph g p
  let K : Phase → PendulumVaryingCoordinates := hLocal.localInverse
  let Q : ℝ → PendulumVaryingCoordinates := K ∘ Z
  have hZ := hη t ht
  have hQt : Q t = p := by
    change K (Z t) = p
    rw [← hStart]
    exact hLocal.localInverse_left_inv hLocal.localInverse_mem_target
  have hT : Tendsto Z (𝓝 t) (𝓝 (F p)) := by rw [hStart]; exact hZ.1.continuousAt
  have hFZ : F ∘ Q =ᶠ[𝓝 t] Z := hLocal.localInverse_eventuallyEq_right.comp_tendsto hT
  have hK : MDifferentiableAt IP JF K (Z t) := by
    rw [← hStart]; exact hLocal.localInverse_mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt JR JF Q t := hK.comp t hZ.1
  refine ⟨Q,hQt,?_,hQ,?_⟩
  · filter_upwards [hFZ] with s hs
    change F (Q s) = Z s at hs
    have hJ : (Q s).2 = j := calc
      _ = nativeAngularMomentum (F (Q s)) := (varyingMomentumAngle_momentum g (Q s)).symm
      _ = nativeAngularMomentum (Z s) := congrArg nativeAngularMomentum hs
      _ = j := (η s).property
    change actualPendulumLevelHeightProduct hj (η s) = varyingAngleLevelCoordinates g (Q s)
    apply (actualPendulumLevelHeightProduct hj).symm.injective
    rw [(actualPendulumLevelHeightProduct hj).symm_apply_apply]
    apply Subtype.ext
    calc
      Z s = F (Q s) := hs.symm
      _ = angularMeridianPhase g j (Q s).1 :=
        congrArg (fun m => angularMeridianPhase g m (Q s).1) hJ
  · have hF : MDifferentiableAt JF IP F (Q t) :=
      (varyingMomentumAngle_smooth_native g).contMDiffAt.mdifferentiableAt (by simp)
    let DQ : ℝ →L[ℝ] PendulumVaryingModel := mfderiv JR JF Q t
    let L' : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F (Q t)
    have hL' : L' = L := by unfold L' L; rw [hQt]
    have hh : (mfderiv JR IP (F ∘ Q) t : ℝ →L[ℝ] PendulumPhaseModel) = L'.comp DQ :=
      mfderiv_comp t hF hQ
    have he : (mfderiv JR IP (F ∘ Q) t : ℝ →L[ℝ] PendulumPhaseModel) = mfderiv JR IP Z t := hFZ.mfderiv_eq
    rw [he,hL'] at hh
    have hd := congrArg (fun D : ℝ →L[ℝ] PendulumPhaseModel => D (1 : ℝ)) hh
    have hOrig : IsActualSphericalPendulumHamiltonianVector (F p) (mfderiv JR IP Z t (1 : ℝ)) := by
      rw [hStart]
      exact hZ.2
    have hU := varyingMomentumAngle_hamiltonianVector_unique g p _ hOrig
    change (mfderiv JR IP Z t (1 : ℝ)) = L (DQ (1 : ℝ)) at hd
    change (mfderiv JR IP Z t (1 : ℝ)) = L (sphericalVaryingHamiltonianVector (includeVaryingCoordinates p)) at hU
    exact (varyingMomentumAngle_mfderiv_bijective g p).1 (hd.symm.trans hU)

#print axioms varyingAngleLevelCoordinates_smooth
#print axioms varyingParameterAngle_mfderiv
#print axioms varyingParameterPair_mfderiv
#print axioms actualOriginalTrajectory_localCoordinates
end CannasHarness.Smooth.Ch24HW18
