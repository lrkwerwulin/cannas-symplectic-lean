import CannasHarness.Chapter24ActualHW18QuadratureFTC
import CannasHarness.Chapter24ActualHW18ReducedTrajectoryCoordinates
import CannasHarness.Chapter24ActualHW18VaryingMomentumDynamics

/-! Genuine lift of a reduced integral curve by time quadrature. The
initial point can be any actual phase point on the given orbit. No
monotone height, height-velocity division, or choice of a global angle
chart is imposed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function Set
namespace CannasHarness.Smooth.Ch24HW18

local instance quadratureLiftFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def actualReducedPendulumHeightPath {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (t : ℝ) : AxialHeightDomain := (actualPendulumReducedHeightMomentum hj (r t)).1

def actualQuadratureParameters {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (t₀ t : ℝ) : PendulumVaryingCoordinates :=
  ((sphericalPendulumAngularQuadrature j (actualReducedPendulumHeightPath hj r) t₀ t,
    actualPendulumReducedHeightMomentum hj (r t)),j)

def IsActualOriginalSphericalPendulumIntegralCurveOn (f : ℝ → Phase) (U : Set ℝ) : Prop :=
  ∀ t ∈ U, MDifferentiableAt JR IP f t ∧
    IsActualSphericalPendulumHamiltonianVector (f t) (mfderiv JR IP f t (1 : ℝ))

theorem actualQuadratureParameters_hasVelocity {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hr : IsActualReducedPendulumIntegralCurveOn hj r U) {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    MDifferentiableAt JR JF (actualQuadratureParameters hj r t₀) t ∧
    mfderiv JR JF (actualQuadratureParameters hj r t₀) t (1 : ℝ) =
      sphericalVaryingHamiltonianVector (includeVaryingCoordinates (actualQuadratureParameters hj r t₀ t)) := by
  let R := actualPendulumReducedHeightMomentum hj ∘ r
  let z := actualReducedPendulumHeightPath hj r
  let θ := sphericalPendulumAngularQuadrature j z t₀
  let Q := actualQuadratureParameters hj r t₀
  have hcont : ContinuousOn z U := continuousOn_of_forall_continuousAt fun s hs =>
    ((actualReducedTrajectoryCoordinates_derivative hj r hr hs).1.continuousAt).fst
  have hθ := sphericalPendulumAngularQuadrature_hasDerivAt j z hU hConn hcont ht₀ ht
  have hR := actualReducedTrajectoryCoordinates_derivative hj r hr ht
  let Dθ : ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ (sphericalAngularSpeed j (z t).val)
  let DR : ℝ →L[ℝ] PendulumReducedModel := mfderiv JR JP R t
  let D : ℝ →L[ℝ] PendulumVaryingModel := (Dθ.prod DR).prod (0 : ℝ →L[ℝ] ℝ)
  have hθ' : HasMFDerivAt JR JR θ t Dθ := hθ.hasFDerivAt.hasMFDerivAt
  have hR' : HasMFDerivAt JR JP R t DR := hR.1.hasMFDerivAt
  have hj' : HasMFDerivAt JR JR (fun _ : ℝ => j) t (0 : ℝ →L[ℝ] ℝ) := hasMFDerivAt_const j t
  have hD : HasMFDerivAt JR JF Q t D := by
    rw [pendulumVaryingModel_withCorners,pendulumAngularModel_withCorners]
    exact (hθ'.prodMk hR').prodMk hj'
  refine ⟨hD.mdifferentiableAt,?_⟩
  have hD' : (mfderiv JR JF Q t : ℝ →L[ℝ] PendulumVaryingModel) = D := hD.mfderiv
  have hv := congrArg (fun L : ℝ →L[ℝ] PendulumVaryingModel => L (1 : ℝ)) hD'
  have hθVal : Dθ 1 = sphericalAngularSpeed j (z t).val := by
    unfold Dθ
    rw [ContinuousLinearMap.toSpanSingleton_apply,one_smul]
  have hRVal : DR 1 = (pendulumReducedHorizontal (actualPendulumReducedChart hj (r t)),
      pendulumReducedVertical j (actualPendulumReducedChart hj (r t))) := hR.2
  have hDVal : D 1 = sphericalVaryingHamiltonianVector (includeVaryingCoordinates (Q t)) := by
    change ((Dθ 1,DR 1),(0 : ℝ)) = _
    rw [hθVal,hRVal]
    rfl
  exact hv.trans hDVal

def actualPendulumQuadratureLift {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (g₀ : Circle) (t₀ : ℝ) : ℝ → Phase :=
  varyingMomentumAngle g₀ ∘ actualQuadratureParameters hj r t₀

theorem actualPendulumQuadratureLift_is_original {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hr : IsActualReducedPendulumIntegralCurveOn hj r U) (g₀ : Circle) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    IsActualOriginalSphericalPendulumIntegralCurveOn (actualPendulumQuadratureLift hj r g₀ t₀) U := by
  intro t ht
  let Q := actualQuadratureParameters hj r t₀
  let F := varyingMomentumAngle g₀
  have hQ := actualQuadratureParameters_hasVelocity hj r hU hConn hr ht₀ ht
  have hF : MDifferentiableAt JF IP F (Q t) :=
    (varyingMomentumAngle_smooth_native g₀).contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hF.comp t hQ.1,?_⟩
  have hc := mfderiv_comp t hF hQ.1
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel := mfderiv JF IP F (Q t)
  let D : ℝ →L[ℝ] PendulumVaryingModel := mfderiv JR JF Q t
  change (mfderiv JR IP (F ∘ Q) t : ℝ →L[ℝ] PendulumPhaseModel) = L.comp D at hc
  have hv := congrArg (fun K : ℝ →L[ℝ] PendulumPhaseModel => K (1 : ℝ)) hc
  change mfderiv JR IP (F ∘ Q) t (1 : ℝ) = L (D 1) at hv
  have hD : D 1 = sphericalVaryingHamiltonianVector (includeVaryingCoordinates (Q t)) := hQ.2
  change IsActualSphericalPendulumHamiltonianVector (F (Q t)) (mfderiv JR IP (F ∘ Q) t (1 : ℝ))
  rw [hv,hD]
  exact varyingMomentumAngle_hamiltonianVector g₀ (Q t)

def actualPendulumQuadratureLevelLift {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (g₀ : Circle) (t₀ t : ℝ) : MomentumLevel j :=
  ⟨actualPendulumQuadratureLift hj r g₀ t₀ t, varyingMomentumAngle_momentum g₀ (actualQuadratureParameters hj r t₀ t)⟩

theorem actualPendulumQuadratureLevelLift_coordinates {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (g₀ : Circle) (t₀ t : ℝ) :
    actualPendulumQuadratureLevelLift hj r g₀ t₀ t = (actualPendulumLevelHeightProduct hj).symm
      (Circle.exp (sphericalPendulumAngularQuadrature j (actualReducedPendulumHeightPath hj r) t₀ t)*g₀,
       actualPendulumReducedHeightMomentum hj (r t)) :=
  Subtype.ext rfl

theorem actualPendulumQuadratureLevelLift_projects {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (g₀ : Circle) (t₀ t : ℝ) :
    pendulumOrbitProjection (actualPendulumQuadratureLevelLift hj r g₀ t₀ t) = r t := by
  apply (actualPendulumReducedHeightMomentum hj).injective
  rw [actualPendulumLevelHeightProduct_projection hj,actualPendulumQuadratureLevelLift_coordinates hj,
    (actualPendulumLevelHeightProduct hj).apply_symm_apply]

theorem actualPendulumQuadratureLevelLift_initial {j : ℝ} (hj : j ≠ 0) (r : ℝ → ActualPendulumOrbit j)
    (t₀ : ℝ) (p₀ : MomentumLevel j) (h₀ : pendulumOrbitProjection p₀ = r t₀) :
    actualPendulumQuadratureLevelLift hj r (actualPendulumLevelHeightProduct hj p₀).1 t₀ t₀ = p₀ := by
  rw [actualPendulumQuadratureLevelLift_coordinates hj]
  simp only [sphericalPendulumAngularQuadrature_at_start,Circle.exp_zero,one_mul,← h₀,
    actualPendulumLevelHeightProduct_projection hj,Prod.mk.eta,
    (actualPendulumLevelHeightProduct hj).symm_apply_apply]

#print axioms actualQuadratureParameters_hasVelocity
#print axioms actualPendulumQuadratureLift_is_original
#print axioms actualPendulumQuadratureLevelLift_projects
#print axioms actualPendulumQuadratureLevelLift_initial
end CannasHarness.Smooth.Ch24HW18
