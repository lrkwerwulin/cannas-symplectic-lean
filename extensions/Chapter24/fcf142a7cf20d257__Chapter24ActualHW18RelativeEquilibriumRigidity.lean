import CannasHarness.Chapter24ActualHW18ActualRelativeEquilibriumMotion
import CannasHarness.Chapter24ActualHW18FullQuadrature
import CannasHarness.Chapter24ActualHW18ReducedSmoothDynamics

/-! Any actual original solution through a lift of the unique reduced
equilibrium is the corresponding horizontal trajectory. This follows
from conservation of the actual reduced Hamiltonian and its unique
bottom point, without an assumed ODE uniqueness theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Interval
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance relativeRigidityFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)

theorem actualPendulumReducedEquilibrium_unique_at_its_energy {j : ℝ} (hj : j ≠ 0)
    (q : ActualPendulumOrbit j) (hq : IsActualReducedPendulumEquilibrium hj q)
    (r : ActualPendulumOrbit j)
    (h : actualPendulumReducedHamiltonian hj r = actualPendulumReducedHamiltonian hj q) : r = q := by
  let E := actualPendulumReducedHeightMomentum hj
  obtain ⟨c,⟨hc,hm⟩,_⟩ := sphericalEffectiveHeightPotential_uniqueMinimum j hj
  have hq0 := (actualReducedPendulumEquilibrium_coordinates hj q).1 hq
  change (E q).2 = 0 ∧ sphericalHeightPotentialSlope j (E q).1.val = 0 at hq0
  have hqc : (E q).1.val = c :=
    (sphericalHeightPotentialSlope_strictMono j hj).injOn (E q).1.property hc
      (hq0.2.trans (sphericalHeightPotentialSlope_eq_zero_at_minimum j hc hm).symm)
  have hqE : actualPendulumReducedHamiltonian hj q = sphericalEffectiveHeightPotential j c :=
    (actualHeightEnergy_bottom_level j hj hc hm (E q).1 (E q).2).2 ⟨hqc,hq0.1⟩
  have hr0 := (actualHeightEnergy_bottom_level j hj hc hm (E r).1 (E r).2).1 (h.trans hqE)
  exact E.injective (Prod.ext (Subtype.ext (hr0.1.trans hqc.symm)) (hr0.2.trans hq0.1.symm))

theorem actualReducedPendulumAlongTrajectory_hasDerivAt_zero {j : ℝ} (hj : j ≠ 0)
    (r : ℝ → ActualPendulumOrbit j) {U : Set ℝ} (hr : IsActualReducedPendulumIntegralCurveOn hj r U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (actualPendulumReducedHamiltonian hj ∘ r) 0 t := by
  letI := actualPendulumOrbitCharts hj
  let H := actualPendulumReducedHamiltonian hj
  let D : PendulumReducedModel →L[ℝ] ℝ := mfderiv JZ JR H (r t)
  let L : ℝ →L[ℝ] PendulumReducedModel := mfderiv JR JZ r t
  let x := actualPendulumReducedChart hj (r t)
  let X := actualPendulumReducedHamiltonianVector hj (r t)
  have hR := hr t ht
  have hH : MDifferentiableAt JZ JR H (r t) :=
    (actualPendulumReducedHamiltonian_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  have hD : D = pendulumReducedDifferential j x := actualPendulumReducedHamiltonian_mfderiv hj (r t)
  have hv : L (1 : ℝ) = X := hR.2
  have hc : (mfderiv JR JR (H ∘ r) t : ℝ →L[ℝ] ℝ) = D.comp L := mfderiv_comp t hH hR.1
  have hC := congrArg (fun M : ℝ →L[ℝ] ℝ => M (1 : ℝ)) hc
  have hEval : mfderiv JR JR (H ∘ r) t (1 : ℝ) = 0 := by
    change mfderiv JR JR (H ∘ r) t (1 : ℝ) = D (L 1) at hC
    rw [hC,hD,hv]
    change (-X.2)*X.1 + X.1*X.2 = 0
    ring
  have hf : HasFDerivAt (H ∘ r) (mfderiv JR JR (H ∘ r) t) t := by
    rw [mfderiv_eq_fderiv]
    exact (hH.comp t hR.1).differentiableAt.hasFDerivAt
  exact hf.hasDerivAt.congr_deriv hEval

theorem actualReducedPendulumTrajectory_through_equilibrium_constant {j : ℝ} (hj : j ≠ 0)
    (r : ℝ → ActualPendulumOrbit j) {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hr : IsActualReducedPendulumIntegralCurveOn hj r U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hq : IsActualReducedPendulumEquilibrium hj (r t₀)) :
    EqOn r (fun _ => r t₀) U := by
  let f := actualPendulumReducedHamiltonian hj ∘ r
  have hf (t : ℝ) (ht : t ∈ U) : HasDerivAt f 0 t :=
    actualReducedPendulumAlongTrajectory_hasDerivAt_zero hj r hr ht
  have hdiff : DifferentiableOn ℝ f U := fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  have hderiv : EqOn (deriv f) 0 U := fun t ht => (hf t ht).deriv
  intro t ht
  apply actualPendulumReducedEquilibrium_unique_at_its_energy hj (r t₀) hq
  exact hU.is_const_of_deriv_eq_zero (hConn.convex : Convex ℝ U).isPreconnected hdiff hderiv ht ht₀

theorem actualOriginalTrajectory_through_relativeEquilibrium_eq_rotation {j : ℝ} (hj : j ≠ 0)
    (η : ℝ → MomentumLevel j) {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hq : IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection (η t₀))) :
    EqOn η (actualPendulumRelativeOrbit hj (η t₀) t₀) U := by
  let r := pendulumOrbitProjection ∘ η
  let z := actualReducedPendulumHeightPath hj r
  let g := actualOriginalPendulumAzimuth hj η t₀
  have hquad := actualOriginalTrajectory_is_time_quadrature hj η hU hConn hη ht₀
  have hr : EqOn r (fun _ => r t₀) U :=
    actualReducedPendulumTrajectory_through_equilibrium_constant hj r hU hConn hquad.1 ht₀ hq
  intro t ht
  have hθ : sphericalPendulumAngularQuadrature j z t₀ t =
      sphericalPendulumAngularQuadrature j (fun _ => z t₀) t₀ t := by
    unfold sphericalPendulumAngularQuadrature
    apply intervalIntegral.integral_congr
    intro s hs
    have he := hr (hConn.uIcc_subset ht₀ ht hs)
    change r s = r t₀ at he
    change sphericalAngularSpeed j (actualPendulumReducedHeightMomentum hj (r s)).1.val =
      sphericalAngularSpeed j (actualPendulumReducedHeightMomentum hj (r t₀)).1.val
    rw [he]
  have hrt : r t = r t₀ := hr ht
  calc
    η t = actualPendulumQuadratureLevelLift hj r g t₀ t := hquad.2 ht
    _ = actualPendulumQuadratureLevelLift hj (fun _ => r t₀) g t₀ t := by
      rw [actualPendulumQuadratureLevelLift_coordinates hj,actualPendulumQuadratureLevelLift_coordinates hj]
      change (actualPendulumLevelHeightProduct hj).symm
        (Circle.exp (sphericalPendulumAngularQuadrature j z t₀ t)*g,actualPendulumReducedHeightMomentum hj (r t)) =
          (actualPendulumLevelHeightProduct hj).symm
            (Circle.exp (sphericalPendulumAngularQuadrature j (fun _ => z t₀) t₀ t)*g,
              actualPendulumReducedHeightMomentum hj (r t₀))
      rw [hθ,hrt]
    _ = actualPendulumRelativeOrbit hj (η t₀) t₀ t :=
      (actualPendulumRelativeOrbit_eq_quadrature hj (η t₀) t₀ t).symm

#print axioms actualPendulumReducedEquilibrium_unique_at_its_energy
#print axioms actualReducedPendulumAlongTrajectory_hasDerivAt_zero
#print axioms actualReducedPendulumTrajectory_through_equilibrium_constant
#print axioms actualOriginalTrajectory_through_relativeEquilibrium_eq_rotation
end CannasHarness.Smooth.Ch24HW18
