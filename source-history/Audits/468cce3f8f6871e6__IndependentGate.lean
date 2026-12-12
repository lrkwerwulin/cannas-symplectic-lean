import CannasHarness.Chapter30ActualRegularLevelSmoothLift

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawRegularNativeLevel

local notation "RawAmbient" => EuclideanSpace ℝ (Fin 4)
local notation "RawTarget" => EuclideanSpace ℝ (Fin 2)
local notation "Kmod" => ActualNativeRegularLevelModel RawAmbient RawTarget

theorem raw_linear_level_all_points_regular
    (D : RawAmbient→L[ℝ]RawTarget) (hD : Surjective D) (a : RawTarget) :
    ∀ p : ActualNativeRegularLevel D a, Surjective (nativeRegularLevelDerivative (E:=RawAmbient) D p) := by
  intro p
  change Surjective (mfderiv 𝓘(ℝ,RawAmbient) 𝓘(ℝ,RawTarget) D p.val)
  rw [mfderiv_eq_fderiv,D.fderiv]
  exact hD

/-- Native four-to-two rank check. The actual literal fibre is a
closed embedded two-manifold and the actual tangent is the kernel.
No level atlas, choice of inverse, rank basis or embedding is input. -/
theorem raw_linear_level_two_dimensional_native_embedding
    (D : RawAmbient→L[ℝ]RawTarget) (hD : Surjective D) (a : RawTarget) :
    let hReg := raw_linear_level_all_points_regular D hD a
    let hSmooth : ContMDiff 𝓘(ℝ,RawAmbient) 𝓘(ℝ,RawTarget) ∞ D := D.contDiff.contMDiff
    letI := actualNativeRegularLevelChartedSpace D hSmooth a hReg
    letI := actualNativeRegularLevel_isManifold D hSmooth a hReg
    finrank ℝ Kmod=2 ∧
      IsClosedSmoothEmbedding (E:=RawAmbient) (F:=Kmod) (Subtype.val : ActualNativeRegularLevel D a→RawAmbient) ∧
      ∀ p : ActualNativeRegularLevel D a,
        LinearMap.range (mfderiv 𝓘(ℝ,Kmod) 𝓘(ℝ,RawAmbient)
          (Subtype.val : ActualNativeRegularLevel D a→RawAmbient) p).toLinearMap=
          LinearMap.ker D.toLinearMap := by
  let hReg := raw_linear_level_all_points_regular D hD a
  let hSmooth : ContMDiff 𝓘(ℝ,RawAmbient) 𝓘(ℝ,RawTarget) ∞ D := D.contDiff.contMDiff
  letI := actualNativeRegularLevelChartedSpace D hSmooth a hReg
  letI := actualNativeRegularLevel_isManifold D hSmooth a hReg
  refine ⟨?_,(actualNativeRegularLevelClosedSubmanifold D hSmooth a hReg).closedEmbedding,fun p => ?_⟩
  · simp [ActualNativeRegularLevelModel]
  · have h := actualNativeRegularLevel_inclusion_range_eq_kernel D hSmooth a hReg p
    change _=LinearMap.ker (mfderiv 𝓘(ℝ,RawAmbient) 𝓘(ℝ,RawTarget) D p.val : RawAmbient→L[ℝ]RawTarget).toLinearMap at h
    rwa [mfderiv_eq_fderiv,D.fderiv] at h

#print axioms raw_linear_level_two_dimensional_native_embedding
end CannasHarness.Smooth.Ch30BookCircle.RawRegularNativeLevel
