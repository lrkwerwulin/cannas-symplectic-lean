import CannasHarness.Chapter28ActualMultiplicativePhaseGlobalMomentHomeomorphism
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology
open scoped ContDiff
open CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid
open CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence
open CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary

namespace RawActualRadialPhaseGlue

def base : Set ℝ := Icc 0 1

def openPatches (i : Fin 2) : Set ℝ := if i=0 then Iio (3/4:ℝ) else Ioi (1/4:ℝ)

theorem openPatches_open (i : Fin 2) : IsOpen (openPatches i) := by
  unfold openPatches
  split <;> first | exact isOpen_Iio | exact isOpen_Ioi

theorem openPatches_cover : base⊆⋃ i,openPatches i := by
  intro x _hx
  apply mem_iUnion.mpr
  by_cases h : x<(3/4:ℝ)
  · exact ⟨0,by simpa [openPatches] using h⟩
  · have h' : (1/4:ℝ)<x := by linarith only [not_lt.mp h]
    exact ⟨1,by simpa [openPatches] using h'⟩

def calibrate (i : Fin 2) : Circle := if i=0 then 1 else -1

def phaseTransition (i j : Fin 2) (_ : ℝ) (_ : Fin 1) : Circle := (calibrate i)⁻¹*calibrate j

theorem phaseTransition_nontrivial : phaseTransition 0 1 0 0=(-1:Circle) := by
  simp [phaseTransition,calibrate]

theorem phaseTransition_smooth (i j : Fin 2) (l : Fin 1) :
    ContDiffOn ℝ ∞ (fun x=>(phaseTransition i j x l:ℂ)) ((base∩openPatches i)∩openPatches j) :=
  contDiff_const.contDiffOn

theorem phaseTransition_cocycle (k i j : Fin 2) (x : ℝ) :
    phaseTransition k i x*phaseTransition i j x=phaseTransition k j x := by
  funext l
  change ((calibrate k)⁻¹*calibrate i)*((calibrate i)⁻¹*calibrate j)=(calibrate k)⁻¹*calibrate j
  rw [mul_assoc,←mul_assoc (calibrate i),mul_inv_cancel,one_mul]

example : ∃ m : ℕ,0<m ∧ ∀ q∈base,∀ l<m,∃ i, MapsTo (actualMomentRadialPath (0:ℝ) q)
      (Icc (actualMomentGridTime m l) (actualMomentGridTime m (l+1))) (base∩openPatches i) :=
  exists_actual_compact_moment_uniform_radial_grid base isCompact_Icc (convex_Icc _ _) 0
    (by change (0:ℝ)∈Icc 0 1; norm_num) openPatches openPatches_open openPatches_cover

example : ∃ σ : Fin 2→ℝ→Fin 1→Circle,
    (∀ i,ContinuousOn (σ i) (base∩openPatches i)) ∧
      ∀ i j x,x∈(base∩openPatches i)∩openPatches j→σ j x=phaseTransition i j x*σ i x := by
  have hI : (interior base).Nonempty := by
    change (interior (Icc (0:ℝ) 1)).Nonempty
    rw [interior_Icc]
    exact ⟨1/2,by norm_num⟩
  exact exists_actual_relative_radial_phase_coboundary base isCompact_Icc (convex_Icc _ _) hI
    openPatches openPatches_open openPatches_cover phaseTransition phaseTransition_smooth
    (fun k i j x _ _ _ _=>phaseTransition_cocycle k i j x)

example (x : ℝ) : actualMomentRadialPath 0 x (actualMomentGridTime 12 12)=x :=
  actualRadialGridPoint_end _ _ _ (by norm_num)

end RawActualRadialPhaseGlue

#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPath
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentGridTime
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPath_continuous
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPath_maps_base
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPath_dist_time
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPath_dist_endpoint
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.exists_actual_compact_moment_uniform_radial_grid
#print axioms CannasHarness.Chapter28ActualCompactMomentUniformRadialGrid.actualMomentRadialPiece_chart_stable
#print axioms CannasHarness.Chapter28ActualFiniteChartTransportRecursion.actualFiniteChartTransport
#print axioms CannasHarness.Chapter28ActualFiniteChartTransportRecursion.actualFiniteChartTransport_compare
#print axioms CannasHarness.Chapter28ActualFiniteChartTransportRecursion.actualFiniteChartTransport_same_end_chart
#print axioms CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary.chooseActualRadialGridLabels
#print axioms CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary.chooseActualRadialGridLabels_end
#print axioms CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary.chooseActualRadialGridLabels_valid
#print axioms CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary.actualRadialGridLabels_locally_stable
#print axioms CannasHarness.Chapter28ActualMomentRadialPhaseCoboundary.exists_actual_relative_radial_phase_coboundary
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialGridSegmentIn
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualMomentGridTime_nondecreasing
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualMomentGridTime_zero
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualMomentGridTime_end
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialGridPoint_zero
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialGridPoint_end
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialGridSegmentIn.left
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialGridSegmentIn.right
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialConnectionPhase
#print axioms CannasHarness.Chapter28ActualMomentRadialTransportChartIndependence.actualRadialConnectionPhase_compare
#print axioms CannasHarness.Chapter28ActualMultiplicativePhaseGlobalMomentHomeomorphism.exists_actual_global_moment_homeomorphism_from_phase_cocycle
#print axioms CannasHarness.Chapter28ActualRelativeRadialTransportContinuity.actualRelativeRadialTransport_continuous_parameter
#print axioms CannasHarness.Chapter28ActualRelativeRadialTransportContinuity.actualRadialConnectionPhase_fixed_chart_continuousOn
#print axioms RawActualRadialPhaseGlue.phaseTransition_nontrivial
#print axioms RawActualRadialPhaseGlue.phaseTransition_cocycle
