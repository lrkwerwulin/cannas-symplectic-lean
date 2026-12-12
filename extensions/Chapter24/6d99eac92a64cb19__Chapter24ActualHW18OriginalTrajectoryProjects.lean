import CannasHarness.Chapter24ActualHW18OriginalTrajectoryLocalCoordinates

/-! Every original integral curve in the literal nonzero momentum
level projects to a genuine reduced Hamiltonian integral curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance originalTrajectoryProjectionFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)
local notation "JC" => ModelWithCorners.prod (𝓡 1) (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ))
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

def varyingAngleReducedProjection {j : ℝ} (hj : j ≠ 0) (g : Circle) :
    PendulumVaryingCoordinates → ActualPendulumOrbit j :=
  actualOrbitFromLevelCoordinates hj ∘ varyingAngleLevelCoordinates g

theorem varyingAngleReducedProjection_smooth {j : ℝ} (hj : j ≠ 0) (g : Circle) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JF JZ ∞ (varyingAngleReducedProjection hj g) := by
  letI := actualPendulumOrbitCharts hj
  exact (actualOrbitFromLevelCoordinates_smooth hj).comp (varyingAngleLevelCoordinates_smooth g)

theorem varyingAngleReducedProjection_mfderiv {j : ℝ} (hj : j ≠ 0) (g : Circle)
    (p : PendulumVaryingCoordinates) :
    letI := actualPendulumOrbitCharts hj
    mfderiv JF JZ (varyingAngleReducedProjection hj g) p =
      (ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel).comp (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ) := by
  letI := actualPendulumOrbitCharts hj
  let Q := actualOrbitFromLevelCoordinates hj
  let C := varyingAngleLevelCoordinates g
  let S : PendulumLevelCoordinates → PendulumReducedCoordinates := Prod.snd
  let M : PendulumVaryingModel →L[ℝ] PendulumLevelModel := mfderiv JF JC C p
  let L : PendulumLevelModel →L[ℝ] PendulumReducedModel := mfderiv JC JZ Q (C p)
  let L' : PendulumLevelModel →L[ℝ] PendulumReducedModel := mfderiv JC JP S (C p)
  have hC : MDifferentiableAt JF JC C p :=
    (varyingAngleLevelCoordinates_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt JC JZ Q (C p) :=
    (actualOrbitFromLevelCoordinates_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  have hS : MDifferentiableAt JC JP S (C p) := mdifferentiableAt_snd
  have hL : L = L' := (actualOrbitFromLevelCoordinates_mfderiv hj (C p)).trans mfderiv_snd.symm
  have h : (mfderiv JF JZ (Q ∘ C) p : PendulumVaryingModel →L[ℝ] PendulumReducedModel) = L.comp M :=
    mfderiv_comp p hQ hC
  have h' : (mfderiv JF JP (S ∘ C) p : PendulumVaryingModel →L[ℝ] PendulumReducedModel) = L'.comp M :=
    mfderiv_comp p hS hC
  rw [hL] at h
  exact h.trans (h'.symm.trans (varyingParameterPair_mfderiv p))

theorem actualOriginalTrajectory_projectsTo_reduced {j : ℝ} (hj : j ≠ 0) (η : ℝ → MomentumLevel j)
    {U : Set ℝ} (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U) :
    IsActualReducedPendulumIntegralCurveOn hj (pendulumOrbitProjection ∘ η) U := by
  letI := actualPendulumOrbitCharts hj
  intro t ht
  let P : ℝ → ActualPendulumOrbit j := pendulumOrbitProjection ∘ η
  let g := (actualPendulumLevelHeightProduct hj (η t)).1
  let p := originalLevelLocalCenter hj (η t)
  let T := varyingAngleReducedProjection hj g
  obtain ⟨Q,hQt,hC,hQ,hv⟩ := actualOriginalTrajectory_localCoordinates hj η hη ht
  change Q t = p at hQt
  change (fun s => actualPendulumLevelHeightProduct hj (η s)) =ᶠ[𝓝 t]
      (varyingAngleLevelCoordinates g ∘ Q) at hC
  have hT : MDifferentiableAt JF JZ T (Q t) :=
    (varyingAngleReducedProjection_smooth hj g).contMDiffAt.mdifferentiableAt (by simp)
  have hEq : P =ᶠ[𝓝 t] T ∘ Q := by
    filter_upwards [hC] with s hs
    change (actualPendulumLevelHeightProduct hj (η s)) = varyingAngleLevelCoordinates g (Q s) at hs
    have h := congrArg (actualPendulumLevelHeightProduct hj).symm hs
    rw [(actualPendulumLevelHeightProduct hj).symm_apply_apply] at h
    exact congrArg pendulumOrbitProjection h
  refine ⟨(hT.comp t hQ).congr_of_eventuallyEq hEq,?_⟩
  let LT : PendulumVaryingModel →L[ℝ] PendulumReducedModel := mfderiv JF JZ T (Q t)
  let DQ : ℝ →L[ℝ] PendulumVaryingModel := mfderiv JR JF Q t
  let L : PendulumVaryingModel →L[ℝ] PendulumReducedModel :=
    (ContinuousLinearMap.snd ℝ ℝ PendulumReducedModel).comp (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ)
  have hL : LT = L := varyingAngleReducedProjection_mfderiv hj g (Q t)
  have hComp : (mfderiv JR JZ (T ∘ Q) t : ℝ →L[ℝ] PendulumReducedModel) = LT.comp DQ :=
    mfderiv_comp t hT hQ
  have hEqD : (mfderiv JR JZ P t : ℝ →L[ℝ] PendulumReducedModel) = mfderiv JR JZ (T ∘ Q) t :=
    hEq.mfderiv_eq
  rw [hL] at hComp
  have hD := congrArg (fun F : ℝ →L[ℝ] PendulumReducedModel => F (1 : ℝ)) (hEqD.trans hComp)
  change (mfderiv JR JZ P t (1 : ℝ)) = L (DQ (1 : ℝ)) at hD
  have hV : DQ 1 = sphericalVaryingHamiltonianVector (includeVaryingCoordinates p) := hv
  change mfderiv JR JZ P t (1 : ℝ) = _
  rw [hD,hV]
  have hZ : actualPendulumReducedChart hj (P t) = (includeVaryingCoordinates p).1.2 :=
    congrArg includeReducedCoordinates (actualPendulumLevelHeightProduct_projection hj (η t))
  change (pendulumReducedHorizontal (includeVaryingCoordinates p).1.2,
    pendulumReducedVertical j (includeVaryingCoordinates p).1.2) =
      (pendulumReducedHorizontal (actualPendulumReducedChart hj (P t)),
      pendulumReducedVertical j (actualPendulumReducedChart hj (P t)))
  rw [hZ]

#print axioms varyingAngleReducedProjection_mfderiv
#print axioms actualOriginalTrajectory_projectsTo_reduced
end CannasHarness.Smooth.Ch24HW18
