import CannasHarness.Chapter17ActualHopfCubeNativeBoundaryAndRank

/-! The box maps to literal AddCircle(1) × the original S³. These
checks use the true chart readout and native tangent maps in all
tested regions instead of treating the phase as a global real chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 50000

noncomputable section
open Function
open scoped Manifold ContDiff
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

namespace Audit.HopfActualCube

def literalMap (p : HopfClockPlane) : HopfUnitCircle × S3 :=
  ((p.1 : HopfUnitCircle),hopfCompactifiedCubeSphere p.2)

def literalTangent (p : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
  mfderiv I₀ Iₚ literalMap p

theorem raw_literal_native_cube_smooth_and_regular (t : ℝ) (x : X3)
    (hx : ∀ i : Fin 3, -1 < x i ∧ x i < 1) :
    ContMDiff I₀ Iₚ ∞ literalMap ∧ Function.Bijective (literalTangent (t,x)) ∧
      0 < Matrix.det (hopfCubeClockMatrix (fderiv ℝ
        (hopfClockChartReadout t 1 actualNorthSign ∘ literalMap) (t,x))) :=
  by
    change ContMDiff I₀ Iₚ ∞ hopfCompactifiedCubeMap ∧
      Bijective (show HopfClockPlane →L[ℝ] HopfClockPlane
        from mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x)) ∧
      0 < Matrix.det (hopfCubeClockMatrix (fderiv ℝ
        (hopfClockChartReadout t 1 actualNorthSign ∘ hopfCompactifiedCubeMap) (t,x)))
    exact ⟨hopfCompactifiedCubeMap_contMDiff,
      hopfCompactifiedCubeMap_native_bijective_interior (z := (t,x)) hx,
      hopfCompactifiedCubeMap_true_clock_north_det (z := (t,x)) hx⟩

#print axioms raw_literal_native_cube_smooth_and_regular

theorem raw_literal_active_atlas_determinant (t : ℝ) (x : X3)
    (hx : ∀ i : Fin 3, -1 < x i ∧ x i < 1) :
    Matrix.det (hopfCubeClockMatrix (fderiv ℝ
      (hopfClockChartReadout t 1 actualNorthSign ∘ literalMap) (t,x))) =
      (hopfCubePhi x - fderiv ℝ hopfCubePhi x x) / (hopfCubePhi x)^4 := by
  have hφ := (hopfCubePhi_pos (x := x) hx).ne'
  have hD := (hopfCompactifiedCubeMap_true_north_readout_jet (z:=(t,x)) hφ).fderiv
  change Matrix.det (hopfCubeClockMatrix (fderiv ℝ
    (hopfClockChartReadout t 1 actualNorthSign ∘ hopfCompactifiedCubeMap) (t,x))) = _
  rw [hD,hopfCubeClockMatrix_north_det hφ,hopfCubeNorthDerivativeMatrix_det hφ,
    (hopfCubePhi_hasFDerivAt x).fderiv]

#print axioms raw_literal_active_atlas_determinant

theorem raw_literal_spatial_faces_and_phase_faces (t a : ℝ) (x v : X3) (i : Fin 3)
    (hx : (x i)^2=1) (hv : v i=0) :
    literalMap (t,x) = ((t : HopfUnitCircle),actualPole 1 actualNorthSign) ∧
      literalTangent (t,x) (a,v) = a • literalTangent (t,x) (1,0) ∧
      literalMap (1,x) = literalMap (0,x) ∧ literalTangent (1,x) = literalTangent (0,x) := by
  have he : hopfClockShift (0,x) = (1,x) := by simp [hopfClockShift]
  have h₁ : hopfCompactifiedCubeMap (hopfClockShift (0,x)) = hopfCompactifiedCubeMap (0,x) :=
    hopfCompactifiedCubeMap_periodOne (0,x)
  have h₂ : (mfderiv I₀ Iₚ hopfCompactifiedCubeMap (hopfClockShift (0,x)) :
      HopfClockPlane →L[ℝ] HopfClockPlane) = mfderiv I₀ Iₚ hopfCompactifiedCubeMap (0,x) :=
    hopfCompactifiedCubeMap_native_periodOne (0,x)
  rw [he] at h₁ h₂
  exact ⟨hopfCompactifiedCubeMap_collapses_spatial_face t i x hx,
    hopfCompactifiedCubeMap_face_tangent_rank_one t a x v i hx hv,h₁,h₂⟩

#print axioms raw_literal_spatial_faces_and_phase_faces

end Audit.HopfActualCube
