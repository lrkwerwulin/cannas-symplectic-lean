import CannasHarness.Chapter24ActualHW18RoundMetricSmoothEnergy

/-! Restrict ambient covectors to the native cotangent fibers, with
continuity in the true bundle topology at both poles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Filter Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance ambientCotangentFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JA" => 𝓘(ℝ,Ambient →L[ℝ] ℝ)
local notation "JB" => 𝓘(ℝ,Model →L[ℝ] Ambient)
local notation "JD" => 𝓘(ℝ,DualModel)

abbrev PendulumAmbientCovector := Ambient →L[ℝ] ℝ

def restrictPendulumCovector (p : Sphere × PendulumAmbientCovector) : Phase :=
  Bundle.TotalSpace.mk' DualModel p.1 (p.2.comp (sphereInclusionDerivative p.1))

set_option maxHeartbeats 420000 in
theorem restrictPendulumCovector_smooth :
    ContMDiff ((IS).prod JA) PhaseI ∞ restrictPendulumCovector := by
  intro p
  let q := p.1
  apply (contMDiffAt_hom_bundle restrictPendulumCovector).2
  refine ⟨contMDiffAt_fst,?_⟩
  have hA : ContMDiffAt ((IS).prod JA) JB ∞
      (roundTangentLocal q ∘ (Prod.fst : Sphere × PendulumAmbientCovector → Sphere)) p :=
    (roundTangentLocal_smoothAt q).comp p contMDiffAt_fst
  have hS : ContMDiffAt ((IS).prod JA) JA ∞
      (Prod.snd : Sphere × PendulumAmbientCovector → PendulumAmbientCovector) p :=
    contMDiffAt_snd
  refine (hS.clm_comp hA).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun y => by
    apply ContinuousLinearMap.ext
    intro v
    change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ y.1
      (y.2 ((sphereInclusionDerivative y.1) ((roundTangentTrivialization q).symmL ℝ y.1 v))) =
      y.2 ((sphereInclusionDerivative y.1) ((roundTangentTrivialization q).symmL ℝ y.1 v))
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl

theorem restrictPendulumCovector_continuous : Continuous restrictPendulumCovector :=
  restrictPendulumCovector_smooth.continuous

def actualPhaseFromAmbientVelocity (p : Sphere × Ambient) : Phase :=
  restrictPendulumCovector (p.1,(innerSL ℝ) p.2)

theorem actualPhaseFromAmbientVelocity_continuous : Continuous actualPhaseFromAmbientVelocity :=
  restrictPendulumCovector_continuous.comp
    (continuous_fst.prodMk ((innerSL ℝ : Ambient →L[ℝ] PendulumAmbientCovector).continuous.comp continuous_snd))

theorem actualPhaseFromAmbientVelocity_recovers (p : Phase) :
    actualPhaseFromAmbientVelocity (p.proj,actualPendulumAmbientMetricDual p) = p := by
  apply Bundle.TotalSpace.ext
  · rfl
  apply heq_of_eq
  apply ContinuousLinearMap.ext
  intro v
  change ⟪actualPendulumAmbientMetricDual p,sphereInclusionDerivative p.proj v⟫_ℝ = p.snd v
  exact (nativeRoundMetricDual_spec p v).symm

theorem restrictPendulumCovector_meridian (z : AxialHeightDomain) (k : ℝ) :
    restrictPendulumCovector (bandMeridian z,k • ambientCoord 2) = meridianCotangentPoint z 0 k := by
  apply Bundle.TotalSpace.ext
  · rfl
  apply heq_of_eq
  apply ContinuousLinearMap.ext
  intro v
  let w := meridianFibreCoordinates z v
  change k*w.2 = (0 / axialRadius z.val)*w.1 + k*w.2
  simp

#print axioms restrictPendulumCovector_smooth
#print axioms actualPhaseFromAmbientVelocity_continuous
#print axioms actualPhaseFromAmbientVelocity_recovers
#print axioms restrictPendulumCovector_meridian
end CannasHarness.Smooth.Ch24HW18
