import CannasHarness.Chapter24ActualHW18FullQuadrature

/-! Original scope audit: arbitrary real interval and any actual original
phase curve on the nonzero momentum level, in both directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalQuadratureAudit

local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem raw_actual_original_nonzero_curves_iff_time_quadrature {j : ℝ} (hj : j ≠ 0)
    (η : ℝ → MomentumLevel j) {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U ↔
      let r := pendulumOrbitProjection ∘ η
      let g := actualOriginalPendulumAzimuth hj η t₀
      IsActualReducedPendulumIntegralCurveOn hj r U ∧
        EqOn η (actualPendulumQuadratureLevelLift hj r g t₀) U := by
  constructor
  · intro h
    exact actualOriginalTrajectory_is_time_quadrature hj η hU hConn h ht₀
  · intro h
    let r := pendulumOrbitProjection ∘ η
    let g := actualOriginalPendulumAzimuth hj η t₀
    let L := actualPendulumQuadratureLift hj r g t₀
    let F : ℝ → Phase := fun s => (η s).val
    have hf := actualPendulumQuadratureLift_is_original hj r hU hConn h.1 g ht₀
    intro t ht
    have e : F =ᶠ[𝓝 t] L :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun s hs => congrArg Subtype.val (h.2 hs)
    have hv := hf t ht
    refine ⟨hv.1.congr_of_eventuallyEq e,?_⟩
    change IsActualSphericalPendulumHamiltonianVector (F t) (mfderiv JR IP F t (1 : ℝ))
    have hD : mfderiv JR IP F t = mfderiv JR IP L t := e.mfderiv_eq
    rw [hD,e.self_of_nhds]
    exact hv.2

theorem raw_actual_recovered_angular_rate {j : ℝ} (hj : j ≠ 0) (η : ℝ → MomentumLevel j)
    {U : Set ℝ} (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t : ℝ} (ht : t ∈ U) :
    let z := (actualPendulumReducedChart hj (pendulumOrbitProjection (η t))).1
    let g := actualOriginalPendulumAzimuth hj η
    (1-z^2)>0 ∧ HasDerivAt (fun s => (g s : ℂ)) (((j/(1-z^2) : ℝ) : ℂ)*Complex.I*(g t : ℂ)) t := by
  exact ⟨axialRadicand_positive (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection (η t))).1,
    actualOriginalTrajectory_azimuth_derivative hj η hη ht⟩

#print axioms raw_actual_original_nonzero_curves_iff_time_quadrature
#print axioms raw_actual_recovered_angular_rate
end CannasHarness.Smooth.Ch24HW18.OriginalQuadratureAudit
