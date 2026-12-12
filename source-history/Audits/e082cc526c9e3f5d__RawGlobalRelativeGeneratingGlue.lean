import CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
open CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
open CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue

namespace RawGlobalRelativeGeneratingGlue

def segment : Set ℝ := Icc 0 1

def twoOpenPatches (i : Fin 2) : Set ℝ := if i=0 then Iio 2 else Ioi (-1)

theorem twoOpenPatches_open (i : Fin 2) : IsOpen (twoOpenPatches i) := by
  unfold twoOpenPatches
  split <;> first | exact isOpen_Iio | exact isOpen_Ioi

theorem twoOpenPatches_cover (x : ℝ) : ∃ i,x∈twoOpenPatches i := by
  by_cases hx : x<2
  · exact ⟨0,by simpa [twoOpenPatches] using hx⟩
  · have hh : (-1:ℝ)<x := by linarith only [not_lt.mp hx]
    exact ⟨1,by simpa [twoOpenPatches] using hh⟩

def rawSegmentPotential (i j : Fin 2) (x : ℝ) : ℝ :=
  ((j.val:ℝ)-(i.val:ℝ))*x

theorem rawSegmentPotential_smooth (i j : Fin 2) :
    ContDiffOn ℝ ∞ (rawSegmentPotential i j) ((segment∩twoOpenPatches i)∩twoOpenPatches j) :=
  (contDiff_const.mul contDiff_id).contDiffOn

theorem rawSegmentPotential_cocycle (k i j : Fin 2) (x : ℝ) :
    rawSegmentPotential k i x+rawSegmentPotential i j x=rawSegmentPotential k j x := by
  unfold rawSegmentPotential
  ring

example : ∃ a : Fin 2→ℝ→ℝ,
    (∀ i,ContDiffOn ℝ ∞ (a i) (segment∩twoOpenPatches i)) ∧
      ∀ i j x,x∈(segment∩twoOpenPatches i)∩twoOpenPatches j →
        a j x-a i x=rawSegmentPotential i j x :=
  exists_actual_relative_additive_coboundary segment isClosed_Icc twoOpenPatches twoOpenPatches_open
    (fun x _=>mem_iUnion.mpr (twoOpenPatches_cover x)) rawSegmentPotential rawSegmentPotential_smooth
    (fun k i j x _ _ _ _=>rawSegmentPotential_cocycle k i j x)

theorem phase_at_literal_closed_endpoint :
    actualRelativeGeneratingPhase (fun _ : Fin 1=>ContinuousLinearMap.apply ℝ ℝ (1:ℝ)) segment
      (fun t : ℝ=>(1/2:ℝ)*t) 0 0=Circle.exp Real.pi := by
  have ha : (interior segment).Nonempty := by
    change (interior (Icc (0:ℝ) 1)).Nonempty
    rw [interior_Icc]
    exact ⟨1/2,by norm_num⟩
  have hmem : (0:ℝ)∈segment := by
    change (0:ℝ)∈Icc 0 1
    norm_num
  have hu : UniqueDiffWithinAt ℝ segment (0:ℝ) :=
    uniqueDiffOn_convex (convex_Icc 0 1) ha 0 hmem
  have hh : HasFDerivAt (fun t : ℝ=>(1/2:ℝ)*t)
    ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) (0:ℝ) := by
    exact (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).const_mul (1/2:ℝ)
  rw [actualRelativeGeneratingPhase,hh.hasFDerivWithinAt.fderivWithin hu]
  congr 1
  rw [ContinuousLinearMap.apply_apply,_root_.smul_apply,ContinuousLinearMap.id_apply]
  change 2*Real.pi*((1/2:ℝ)*1)=Real.pi
  ring

def identityOpenComparison : ActualMomentOpenComparisons (id:ℝ→ℝ) id twoOpenPatches :=
  ⟨fun i=>Homeomorph.refl (id ⁻¹' twoOpenPatches i),fun _ _=>rfl⟩

example : ∃ e : ℝ≃ₜℝ,∀ x,e x=x := by
  obtain ⟨e,he,_he'⟩ := actualMomentOpenComparisons_glue (id:ℝ→ℝ) id continuous_id continuous_id
    twoOpenPatches twoOpenPatches_open twoOpenPatches_cover twoOpenPatches_cover
    identityOpenComparison (fun _ _ _ _ _=>rfl)
  exact ⟨e,he⟩

end RawGlobalRelativeGeneratingGlue

#print axioms CannasHarness.Chapter28ActualFiniteMomentPatchWeights.ActualFiniteMomentPatchWeights
#print axioms CannasHarness.Chapter28ActualFiniteMomentPatchWeights.exists_actual_finite_moment_patch_weights
#print axioms CannasHarness.Chapter28ActualFiniteMomentPatchWeights.ActualFiniteMomentPatchWeights.eq_zero_off_tsupport
#print axioms CannasHarness.Chapter28ActualFiniteMomentPatchWeights.ActualFiniteMomentPatchWeights.eq_zero_off_patch
#print axioms CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue.actualMomentTargetGauge
#print axioms CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue.actualMomentTargetGauge_moment
#print axioms CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue.exists_actual_global_moment_comparison_of_generating_cocycle
#print axioms CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue.ActualMomentOpenComparisons
#print axioms CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue.ActualMomentOpenComparisons.symm_moment
#print axioms CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue.actualMomentOpenComparisons_glue
#print axioms CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection.actualRelativePatchCorrection
#print axioms CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection.actualRelativeWeightedTerm_smooth
#print axioms CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection.actualRelativePatchCorrection_smooth
#print axioms CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection.actualRelativePatchCorrection_difference
#print axioms CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection.exists_actual_relative_additive_coboundary
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.actualMomentPatchWithinGradient_smooth
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.actualRelativeGeneratingCocycle_differential
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.actualRelativeGeneratingPhase
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.actualRelativeGeneratingPhase_continuousOn
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.actualRelativeGeneratingPhase_difference
#print axioms CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases.exists_actual_relative_generating_phase_coboundary
#print axioms RawGlobalRelativeGeneratingGlue.phase_at_literal_closed_endpoint
