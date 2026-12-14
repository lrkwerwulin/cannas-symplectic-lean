import CannasHarness.Chapter26ActualSUCorrectedAmbientCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! The actual ambient inverse of the corrected SU-coordinate map.
The domains retain the positive determinant real part and restrict
to points at which the genuine Fréchet derivative remains an isomorphism.
The true ambient inverse is C∞ throughout the retained target. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def suAmbientIFT (j : n) : OpenPartialHomeomorph Mat Mat :=
  (suCorrectedPhi_contDiff j).contDiffAt.toOpenPartialHomeomorph (suCorrectedPhi j)
    (f' := ContinuousLinearEquiv.refl ℝ Mat) (suCorrectedPhi_hasFDerivAt_one j) (by simp)

@[simp] theorem suAmbientIFT_apply (j : n) (A : Mat) :
    suAmbientIFT j A = suCorrectedPhi j A := rfl

theorem suAmbientIFT_one_source (j : n) : (1:Mat) ∈ (suAmbientIFT j).source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ Mat) (suCorrectedPhi_contDiff j).contDiffAt
    (suCorrectedPhi_hasFDerivAt_one j) (by simp)

theorem suAmbientIFT_zero_target (j : n) : (0:Mat) ∈ (suAmbientIFT j).target := by
  simpa only [suAmbientIFT_apply, suCorrectedPhi_one] using
    (suAmbientIFT j).map_source (suAmbientIFT_one_source j)

@[simp] theorem suAmbientIFT_symm_zero (j : n) : (suAmbientIFT j).symm (0:Mat) = 1 := by
  simpa only [suAmbientIFT_apply, suCorrectedPhi_one] using
    (suAmbientIFT j).left_inv (suAmbientIFT_one_source j)

def suAmbientRegularDomain (j : n) : Set Mat :=
  fderiv ℝ (suCorrectedPhi j) ⁻¹' Set.range ((↑) : (Mat ≃L[ℝ] Mat) → (Mat →L[ℝ] Mat))

theorem suAmbientRegularDomain_open (j : n) : IsOpen (suAmbientRegularDomain j) :=
  ContinuousLinearEquiv.isOpen.preimage ((suCorrectedPhi_contDiff j).continuous_fderiv (by simp))

theorem suAmbientRegularDomain_one (j : n) : (1:Mat) ∈ suAmbientRegularDomain j := by
  refine ⟨ContinuousLinearEquiv.refl ℝ Mat, ?_⟩
  exact (suCorrectedPhi_hasFDerivAt_one j).fderiv.symm

def suAmbientChartSource (j : n) : Set Mat :=
  (suAmbientIFT j).source ∩ ({A : Mat | 0 < A.det.re} ∩ suAmbientRegularDomain j)

def suAmbientChartTarget (j : n) : Set Mat :=
  (suAmbientIFT j).target ∩ (suAmbientIFT j).symm ⁻¹' suAmbientChartSource j

theorem suAmbientChartSource_open (j : n) : IsOpen (suAmbientChartSource j) :=
  (suAmbientIFT j).open_source.inter (actualSU_positiveDet_open.inter (suAmbientRegularDomain_open j))

theorem suAmbientChartTarget_open (j : n) : IsOpen (suAmbientChartTarget j) :=
  (suAmbientIFT j).isOpen_inter_preimage_symm (suAmbientChartSource_open j)

theorem suAmbientChartSource_one (j : n) : (1:Mat) ∈ suAmbientChartSource j :=
  ⟨suAmbientIFT_one_source j, by change 0 < (Matrix.det (1:Mat)).re; simp,
    suAmbientRegularDomain_one j⟩

theorem suAmbientChartTarget_zero (j : n) : (0:Mat) ∈ suAmbientChartTarget j := by
  refine ⟨suAmbientIFT_zero_target j, ?_⟩
  change (suAmbientIFT j).symm 0 ∈ suAmbientChartSource j
  rw [suAmbientIFT_symm_zero]
  exact suAmbientChartSource_one j

theorem suAmbientChart_forward_maps (j : n) :
    MapsTo (suCorrectedPhi j) (suAmbientChartSource j) (suAmbientChartTarget j) := by
  intro A hA
  rw [← suAmbientIFT_apply]
  refine ⟨(suAmbientIFT j).map_source hA.1, ?_⟩
  change (suAmbientIFT j).symm (suAmbientIFT j A) ∈ suAmbientChartSource j
  rw [(suAmbientIFT j).left_inv hA.1]
  exact hA

theorem suAmbientChart_inverse_right (j : n) {X : Mat} (hX : X ∈ suAmbientChartTarget j) :
    suCorrectedPhi j ((suAmbientIFT j).symm X) = X := by
  rw [← suAmbientIFT_apply]
  exact (suAmbientIFT j).right_inv hX.1

theorem suAmbientChart_inverse_left (j : n) {A : Mat} (hA : A ∈ suAmbientChartSource j) :
    (suAmbientIFT j).symm (suCorrectedPhi j A) = A := by
  rw [← suAmbientIFT_apply]
  exact (suAmbientIFT j).left_inv hA.1

theorem suAmbientChartInverse_contDiffAt (j : n) {X : Mat} (hX : X ∈ suAmbientChartTarget j) :
    ContDiffAt ℝ ∞ (suAmbientIFT j).symm X := by
  obtain ⟨e,he⟩ := hX.2.2.2
  have hA : ContDiffAt ℝ ∞ (suCorrectedPhi j) ((suAmbientIFT j).symm X) :=
    (suCorrectedPhi_contDiff j).contDiffAt
  have hd : HasFDerivAt (suCorrectedPhi j) (e : Mat →L[ℝ] Mat) ((suAmbientIFT j).symm X) := by
    rw [he]
    exact (hA.differentiableAt (by simp)).hasFDerivAt
  exact (suAmbientIFT j).contDiffAt_symm hX.1 hd hA

theorem suAmbientChartInverse_contDiffOn (j : n) :
    ContDiffOn ℝ ∞ (suAmbientIFT j).symm (suAmbientChartTarget j) :=
  fun _ h => (suAmbientChartInverse_contDiffAt j h).contDiffWithinAt

theorem suAmbientChartInverse_hasFDerivAt_zero (j : n) :
    HasFDerivAt (suAmbientIFT j).symm (ContinuousLinearMap.id ℝ Mat) (0:Mat) := by
  have hd : HasFDerivAt (suAmbientIFT j)
      ((ContinuousLinearEquiv.refl ℝ Mat) : Mat →L[ℝ] Mat) ((suAmbientIFT j).symm (0:Mat)) := by
    rw [suAmbientIFT_symm_zero]
    exact suCorrectedPhi_hasFDerivAt_one j
  exact (suAmbientIFT j).hasFDerivAt_symm (suAmbientIFT_zero_target j) hd

#print axioms suAmbientIFT
#print axioms suAmbientChartSource_one
#print axioms suAmbientChartTarget_open
#print axioms suAmbientChartInverse_contDiffOn
#print axioms suAmbientChartInverse_hasFDerivAt_zero

end
end CannasHarness.Smooth.Ch26SpecialUnitary
