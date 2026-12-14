import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.NormNum

/-! Literal temporal/global and spatial/slice real derivatives of the same
collapsing disk family. Mixed symmetry on the original open differentiability
domain supplies the initial temporal derivative of its actual spatial jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Function
open scoped Topology
namespace CannasHarness.Ch11ActualCollapsingBishop

abbrev ActualDiskTimeSpace := ℝ × ℂ
abbrev ActualDiskSliceJet := ℂ →L[ℝ] ℂ
abbrev ActualDiskTotalJet := ActualDiskTimeSpace →L[ℝ] ℂ

def actualDiskTimeInsertion : ℝ →L[ℝ] ActualDiskTimeSpace :=
  ContinuousLinearMap.inl ℝ ℝ ℂ

def actualDiskSpaceInsertion : ℂ →L[ℝ] ActualDiskTimeSpace :=
  ContinuousLinearMap.inr ℝ ℝ ℂ

def actualDiskTimeDirection : ActualDiskTimeSpace := actualDiskTimeInsertion 1

def actualDiskReadTime :
    ActualDiskTotalJet →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ actualDiskTimeDirection

def actualDiskReadSpace :
    ActualDiskTotalJet →L[ℝ] ActualDiskSliceJet :=
  (ContinuousLinearMap.compL ℝ ℂ ActualDiskTimeSpace ℂ).flip actualDiskSpaceInsertion

def actualDiskTimeVelocity (G : ActualDiskTimeSpace → ℂ) (p : ActualDiskTimeSpace) : ℂ :=
  actualDiskReadTime (fderiv ℝ G p)

def actualDiskSpaceJet (G : ActualDiskTimeSpace → ℂ) (p : ActualDiskTimeSpace) :
    ActualDiskSliceJet :=
  actualDiskReadSpace (fderiv ℝ G p)

def actualDiskMixedTimeSpaceJet (G : ActualDiskTimeSpace → ℂ) (p : ActualDiskTimeSpace) :
    ActualDiskSliceJet :=
  actualDiskReadSpace (fderiv ℝ (fderiv ℝ G) p actualDiskTimeDirection)

theorem actual_disk_time_insertion_hasFDerivAt (z : ℂ) (t : ℝ) :
    HasFDerivAt (fun s : ℝ => (s,z)) actualDiskTimeInsertion t :=
  (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) z t)

theorem actual_disk_space_insertion_hasFDerivAt (t : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => (t,w)) actualDiskSpaceInsertion z :=
  (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)

theorem actual_disk_time_velocity_is_actual_real_derivative
    {G : ActualDiskTimeSpace → ℂ} {t : ℝ} {z : ℂ} (hG : DifferentiableAt ℝ G (t,z)) :
    HasDerivAt (fun s : ℝ => G (s,z)) (actualDiskTimeVelocity G (t,z)) t :=
  (hG.hasFDerivAt.comp t (actual_disk_time_insertion_hasFDerivAt z t)).hasDerivAt

theorem actual_disk_spatial_jet_is_actual_slice_fderiv
    {G : ActualDiskTimeSpace → ℂ} {t : ℝ} {z : ℂ} (hG : DifferentiableAt ℝ G (t,z)) :
    HasFDerivAt (fun w : ℂ => G (t,w)) (actualDiskSpaceJet G (t,z)) z :=
  hG.hasFDerivAt.comp z (actual_disk_space_insertion_hasFDerivAt t z)

theorem actual_disk_mixed_jet_is_actual_time_derivative_of_spatial_jet
    {G : ActualDiskTimeSpace → ℂ} {t : ℝ} {z : ℂ}
    (hD : DifferentiableAt ℝ (fderiv ℝ G) (t,z)) :
    HasDerivAt (fun s : ℝ => actualDiskSpaceJet G (s,z))
      (actualDiskMixedTimeSpaceJet G (t,z)) t := by
  have hSpatial : HasFDerivAt (actualDiskSpaceJet G)
      (actualDiskReadSpace.comp (fderiv ℝ (fderiv ℝ G) (t,z))) (t,z) :=
    (actualDiskReadSpace.hasFDerivAt).comp (t,z) hD.hasFDerivAt
  exact (hSpatial.comp t (actual_disk_time_insertion_hasFDerivAt z t)).hasDerivAt

theorem actual_disk_read_time_space_derivative_is_actual_velocity_jet
    {G : ActualDiskTimeSpace → ℂ} {t : ℝ} {z : ℂ}
    (hD : DifferentiableAt ℝ (fderiv ℝ G) (t,z)) :
    HasFDerivAt (fun w : ℂ => actualDiskTimeVelocity G (t,w))
      ((actualDiskReadTime.comp (fderiv ℝ (fderiv ℝ G) (t,z))).comp
        actualDiskSpaceInsertion) z :=
  ((actualDiskReadTime.hasFDerivAt).comp (t,z) hD.hasFDerivAt).comp z
    (actual_disk_space_insertion_hasFDerivAt t z)

theorem actual_disk_temporal_and_mixed_readouts_continuous_on_original_open
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U) :
    ContinuousOn (actualDiskTimeVelocity G) U ∧ ContinuousOn (actualDiskMixedTimeSpaceJet G) U := by
  have hF : ContDiffOn ℝ 1 (fderiv ℝ G) U :=
    hG.fderiv_of_isOpen hU (by norm_num)
  have hF2 : ContinuousOn (fderiv ℝ (fderiv ℝ G)) U :=
    hF.continuousOn_fderiv_of_isOpen hU le_rfl
  let evalTime := ContinuousLinearMap.apply ℝ ActualDiskTotalJet actualDiskTimeDirection
  exact ⟨actualDiskReadTime.continuous.comp_continuousOn hF.continuousOn,
    actualDiskReadSpace.continuous.comp_continuousOn (evalTime.continuous.comp_continuousOn hF2)⟩

/-- Both initial identities are compared on the same genuine open slice.
The mixed readout is not a supplied jet and not a zero-extension at
the boundary of the closed disk. -/
theorem actual_collapsing_disk_initial_spatial_and_mixed_jets
    {G : ActualDiskTimeSpace → ℂ} {U : Set ActualDiskTimeSpace} {V : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hG : ContDiffOn ℝ 2 G U)
    (hInitialIn : ∀ z ∈ V, ((0 : ℝ), z) ∈ U)
    (hCollapse : ∀ z ∈ V, G (0,z) = 0)
    (hInitial : ∀ z ∈ V, HasDerivAt (fun s : ℝ => G (s,z)) z 0)
    {z : ℂ} (hz : z ∈ V) :
    actualDiskTimeVelocity G (0,z) = z ∧ actualDiskSpaceJet G (0,z) = 0 ∧
      actualDiskMixedTimeSpaceJet G (0,z) = ContinuousLinearMap.id ℝ ℂ := by
  have hAt (w : ℂ) (hw : w ∈ V) : ContDiffAt ℝ 2 G (0,w) :=
    (hG (0,w) (hInitialIn w hw)).contDiffAt (hU.mem_nhds (hInitialIn w hw))
  have hVelo (w : ℂ) (hw : w ∈ V) : actualDiskTimeVelocity G (0,w) = w :=
    (actual_disk_time_velocity_is_actual_real_derivative
      ((hAt w hw).differentiableAt two_ne_zero)).unique (hInitial w hw)
  have hZero : actualDiskSpaceJet G (0,z) = 0 := by
    have hLocal : (fun w : ℂ => G (0,w)) =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [hV.mem_nhds hz] with w hw using hCollapse w hw
    exact (actual_disk_spatial_jet_is_actual_slice_fderiv
      ((hAt z hz).differentiableAt two_ne_zero)).unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) z).congr_of_eventuallyEq hLocal)
  have hMix : actualDiskMixedTimeSpaceJet G (0,z) = ContinuousLinearMap.id ℝ ℂ := by
    have hLocal : (fun w : ℂ => actualDiskTimeVelocity G (0,w)) =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds hz] with w hw using hVelo w hw
    have hD : DifferentiableAt ℝ (fderiv ℝ G) (0,z) :=
      ((hAt z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hL := (actual_disk_read_time_space_derivative_is_actual_velocity_jet hD).unique
      ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hLocal)
    have hSym : IsSymmSndFDerivAt ℝ G (0,z) := (hAt z hz).isSymmSndFDerivAt (by simp)
    ext v
    change fderiv ℝ (fderiv ℝ G) (0,z) actualDiskTimeDirection (0,v) = v
    rw [hSym.eq]
    exact congrArg (fun L : ActualDiskSliceJet => L v) hL
  exact ⟨hVelo z hz,hZero,hMix⟩

#print axioms actual_disk_time_velocity_is_actual_real_derivative
#print axioms actual_disk_spatial_jet_is_actual_slice_fderiv
#print axioms actual_disk_mixed_jet_is_actual_time_derivative_of_spatial_jet
#print axioms actual_disk_temporal_and_mixed_readouts_continuous_on_original_open
#print axioms actual_collapsing_disk_initial_spatial_and_mixed_jets
end CannasHarness.Ch11ActualCollapsingBishop
