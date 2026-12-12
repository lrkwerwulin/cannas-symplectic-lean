import CannasHarness.Chapter24ActualHW18NativeProjectionReduction
import CannasHarness.Chapter24ActualHW18ReducedHamiltonEquations

/-! Derivatives of actual reduced trajectories in the true previously
accepted height-momentum coordinate homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle Function Set
namespace CannasHarness.Smooth.Ch24HW18

local instance reducedTrajectoryFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

theorem actualReducedHeightMomentumCoordinates_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JP ∞ (actualPendulumReducedHeightMomentum hj) := by
  letI := actualPendulumOrbitCharts hj
  let c := actualPendulumReducedHeightMomentum hj
  have hSm := actualPendulumReducedChart_smooth hj
  have hz : ContMDiff JZ JR ∞ (fun q : ActualPendulumOrbit j => (c q).1.val) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp hSm
  have hZ : ContMDiff JZ JR ∞ (fun q : ActualPendulumOrbit j => (c q).1) :=
    (ContMDiff.subtypeVal_comp_iff AxialHeightDomain (fun q : ActualPendulumOrbit j => (c q).1)).mp hz
  have hk : ContMDiff JZ JR ∞ (fun q : ActualPendulumOrbit j => (c q).2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp hSm
  exact hZ.prodMk hk

theorem actualReducedHeightMomentumCoordinates_mfderiv {j : ℝ} (hj : j ≠ 0)
    (q : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    mfderiv JZ JP (actualPendulumReducedHeightMomentum hj) q =
      ContinuousLinearMap.id ℝ PendulumReducedModel := by
  letI := actualPendulumOrbitCharts hj
  let F := actualPendulumReducedHeightMomentum hj
  let D : PendulumReducedModel →L[ℝ] PendulumReducedModel := mfderiv JZ JP F q
  let L : PendulumReducedModel →L[ℝ] PendulumReducedModel :=
    mfderiv JP JZ includeReducedCoordinates (F q)
  have hF : MDifferentiableAt JZ JP F q :=
    (actualReducedHeightMomentumCoordinates_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt JP JZ includeReducedCoordinates (F q) :=
    includeReducedCoordinates_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp q hL hF
  change (mfderiv JZ JZ (actualPendulumReducedChart hj) q : PendulumReducedModel →L[ℝ] PendulumReducedModel) =
    L.comp D at h
  have hL' : L = ContinuousLinearMap.id ℝ PendulumReducedModel := includeReducedCoordinates_mfderiv (F q)
  rw [actualPendulumReducedChart_mfderiv hj,hL',ContinuousLinearMap.id_comp] at h
  exact h.symm

def IsActualReducedPendulumIntegralCurveOn {j : ℝ} (hj : j ≠ 0)
    (r : ℝ → ActualPendulumOrbit j) (U : Set ℝ) : Prop :=
  letI := actualPendulumOrbitCharts hj
  ∀ t ∈ U, MDifferentiableAt JR JZ r t ∧
    mfderiv JR JZ r t (1 : ℝ) = actualPendulumReducedHamiltonianVector hj (r t)

theorem actualReducedTrajectoryCoordinates_derivative {j : ℝ} (hj : j ≠ 0)
    (r : ℝ → ActualPendulumOrbit j) {U : Set ℝ} (h : IsActualReducedPendulumIntegralCurveOn hj r U)
    {t : ℝ} (ht : t ∈ U) :
    MDifferentiableAt JR JP (actualPendulumReducedHeightMomentum hj ∘ r) t ∧
    mfderiv JR JP (actualPendulumReducedHeightMomentum hj ∘ r) t (1 : ℝ) =
      (pendulumReducedHorizontal (actualPendulumReducedChart hj (r t)),
      pendulumReducedVertical j (actualPendulumReducedChart hj (r t))) := by
  letI := actualPendulumOrbitCharts hj
  let F := actualPendulumReducedHeightMomentum hj
  let D : ℝ →L[ℝ] PendulumReducedModel := mfderiv JR JZ r t
  let L : PendulumReducedModel →L[ℝ] PendulumReducedModel := mfderiv JZ JP F (r t)
  have hw := h t ht
  have hF : MDifferentiableAt JZ JP F (r t) :=
    (actualReducedHeightMomentumCoordinates_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  refine ⟨hF.comp t hw.1,?_⟩
  have hL : L = ContinuousLinearMap.id ℝ PendulumReducedModel := actualReducedHeightMomentumCoordinates_mfderiv hj (r t)
  have hComp : (mfderiv JR JP (F ∘ r) t : ℝ →L[ℝ] PendulumReducedModel) = L.comp D :=
    mfderiv_comp t hF hw.1
  rw [hL,ContinuousLinearMap.id_comp] at hComp
  have hv := congrArg (fun K : ℝ →L[ℝ] PendulumReducedModel => K (1:ℝ)) hComp
  exact hv.trans hw.2

#print axioms actualReducedHeightMomentumCoordinates_smooth
#print axioms actualReducedHeightMomentumCoordinates_mfderiv
#print axioms actualReducedTrajectoryCoordinates_derivative
end CannasHarness.Smooth.Ch24HW18
