import CannasHarness.Chapter24ActualHW18RelativeEquilibriumLatitude
import CannasHarness.Chapter24ActualHW18RelativeEquilibriumDifferentials

/-! The actual relative equilibrium of the original pendulum is the
genuine momentum Hamiltonian circle flow with a constant (nonzero)
time rescaling, as in Exercise 4(c). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Interval
open Set Function Bundle MeasureTheory
namespace CannasHarness.Smooth.Ch24HW18

local instance relativeEqMotionFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

theorem actualPendulumMomentumRotation_is_JHamiltonian {j : ℝ} (hj : j ≠ 0)
    (p : MomentumLevel j) (t : ℝ) :
    let C : ℝ → Phase := fun s => (actualPendulumMomentumRotation p s).val
    MDifferentiableAt JR IP C t ∧
      IsActualSphericalPendulumMomentumVector (C t) (mfderiv JR IP C t (1 : ℝ)) := by
  let e := actualPendulumLevelHeightProduct hj
  let F := varyingMomentumAngle (e p).1
  let Q : ℝ → PendulumVaryingCoordinates := fun s => ((s,(e p).2),j)
  let D : ℝ →L[ℝ] PendulumVaryingModel :=
    ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] PendulumReducedModel)).prod (0 : ℝ →L[ℝ] ℝ)
  have hQ : HasMFDerivAt JR JF Q t D := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    have h0 : HasMFDerivAt JR JP (fun _ : ℝ => (e p).2) t (0 : ℝ →L[ℝ] PendulumReducedModel) :=
      hasMFDerivAt_const (e p).2 t
    have h1 : HasMFDerivAt JR JR (fun _ : ℝ => j) t (0 : ℝ →L[ℝ] ℝ) :=
      hasMFDerivAt_const j t
    exact ((hasMFDerivAt_id (I := JR) t).prodMk h0).prodMk h1
  have hC : (fun s => (actualPendulumMomentumRotation p s).val) = F ∘ Q :=
    funext (actualPendulumMomentumRotation_in_varyingAngle hj p)
  change MDifferentiableAt JR IP (fun s => (actualPendulumMomentumRotation p s).val) t ∧ _
  rw [hC]
  have hF : MDifferentiableAt JF IP F (Q t) :=
    (varyingMomentumAngle_smooth_native (e p).1).contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hF.comp t hQ.mdifferentiableAt,?_⟩
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F (Q t)
  have h := mfderiv_comp t hF hQ.mdifferentiableAt
  have hQ' : (mfderiv JR JF Q t : ℝ →L[ℝ] PendulumVaryingModel) = D := hQ.mfderiv
  change (mfderiv JR IP (F ∘ Q) t : ℝ →L[ℝ] PendulumPhaseModel) = L.comp (mfderiv JR JF Q t) at h
  rw [hQ'] at h
  have hv := congrArg (fun M : ℝ →L[ℝ] PendulumPhaseModel => M (1 : ℝ)) h
  change mfderiv JR IP (F ∘ Q) t (1 : ℝ) = L (D 1) at hv
  have he : D 1 = nativePendulumUnitAngleVector := rfl
  rw [he] at hv
  change IsActualSphericalPendulumMomentumVector (F (Q t)) (mfderiv JR IP (F ∘ Q) t (1 : ℝ))
  rw [hv]
  exact varyingMomentumAngle_momentumHamiltonian (e p).1 (Q t)

theorem sphericalPendulumAngularQuadrature_constant (j : ℝ) (z : AxialHeightDomain) (t₀ t : ℝ) :
    sphericalPendulumAngularQuadrature j (fun _ => z) t₀ t = (t-t₀)*sphericalAngularSpeed j z.val := by
  unfold sphericalPendulumAngularQuadrature
  rw [intervalIntegral.integral_const]
  rfl

theorem actualPendulumRelativeOrbit_eq_quadrature {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) (t₀ t : ℝ) :
    actualPendulumRelativeOrbit hj p t₀ t =
      actualPendulumQuadratureLevelLift hj (fun _ => pendulumOrbitProjection p)
        (actualPendulumLevelHeightProduct hj p).1 t₀ t := by
  let e := actualPendulumLevelHeightProduct hj
  let z := (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1
  let c := actualPendulumRelativeRotationRate hj p
  have hc : c = sphericalAngularSpeed j z.val := rfl
  have hR := actualPendulumMomentumRotation_in_varyingAngle hj p ((t-t₀)*c)
  apply Subtype.ext
  change (actualPendulumMomentumRotation p ((t-t₀)*c)).val =
    varyingMomentumAngle (e p).1
      ((sphericalPendulumAngularQuadrature j (fun _ => z) t₀ t,
        actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)),j)
  rw [sphericalPendulumAngularQuadrature_constant,← hc,actualPendulumLevelHeightProduct_projection hj]
  exact hR

theorem actualPendulumRelativeOrbit_projects {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) (t₀ t : ℝ) :
    pendulumOrbitProjection (actualPendulumRelativeOrbit hj p t₀ t) = pendulumOrbitProjection p := by
  rw [actualPendulumRelativeOrbit_eq_quadrature hj]
  exact actualPendulumQuadratureLevelLift_projects hj _ _ _ _

theorem actualPendulumRelativeOrbit_is_original {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j)
    (hp : IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p)) (t₀ : ℝ) :
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val) univ := by
  let r : ℝ → ActualPendulumOrbit j := fun _ => pendulumOrbitProjection p
  have hr : IsActualReducedPendulumIntegralCurveOn hj r univ := by
    letI := actualPendulumOrbitCharts hj
    intro t _
    refine ⟨mdifferentiableAt_const,?_⟩
    change mfderiv JR 𝓘(ℝ,PendulumReducedModel) (fun _ : ℝ => pendulumOrbitProjection p) t (1 : ℝ) =
      actualPendulumReducedHamiltonianVector hj (pendulumOrbitProjection p)
    rw [mfderiv_const]
    exact hp.symm
  have h := actualPendulumQuadratureLift_is_original hj r isOpen_univ ordConnected_univ hr
    (actualPendulumLevelHeightProduct hj p).1 (mem_univ t₀)
  have he : (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val) =
      actualPendulumQuadratureLift hj r (actualPendulumLevelHeightProduct hj p).1 t₀ :=
    funext fun t => congrArg Subtype.val (actualPendulumRelativeOrbit_eq_quadrature hj p t₀ t)
  rw [he]
  exact h

theorem actualPendulumRelativeOrbit_dH_eq_dJ_multiple {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j)
    (hp : IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p)) (t₀ t : ℝ) :
    let q := (actualPendulumRelativeOrbit hj p t₀ t).val
    mfderiv IP JR actualSphericalPendulumEnergy q =
      actualPendulumRelativeRotationRate hj p • mfderiv IP JR nativeAngularMomentum q := by
  apply (actualRelativeEquilibrium_iff_dH_eq_smul_dJ hj (actualPendulumRelativeOrbit hj p t₀ t) _).2
  rw [actualPendulumRelativeOrbit_projects hj]
  exact ⟨rfl,hp⟩

theorem actualPendulumRelativeOrbit_is_southern {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j)
    (hp : IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p)) (t₀ t : ℝ) :
    axialHeight (actualPendulumRelativeOrbit hj p t₀ t).val.proj < 0 := by
  have he := actualReducedPendulumEquilibrium_south_balance hj (pendulumOrbitProjection p) hp
  rw [← actualPendulumReducedChart_height_eq_base hj,actualPendulumRelativeOrbit_projects hj]
  exact he.1

#print axioms actualPendulumMomentumRotation_is_JHamiltonian
#print axioms actualPendulumRelativeOrbit_eq_quadrature
#print axioms actualPendulumRelativeOrbit_is_original
#print axioms actualPendulumRelativeOrbit_dH_eq_dJ_multiple
#print axioms actualPendulumRelativeOrbit_is_southern
end CannasHarness.Smooth.Ch24HW18
