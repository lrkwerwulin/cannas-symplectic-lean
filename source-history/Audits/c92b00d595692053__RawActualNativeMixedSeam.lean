import CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
import CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace RawActualNativeMixedSeam
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
open CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge

local notation "V" => (Fin 1→ℝ)
local notation "W" => (ℝ×V)

def rawMoment : W→V := Prod.snd
def rawWindows (_ : Bool) : Set V := univ
def rawShift (i : Bool) : ℝ := if i then 2 else 0

def rawWindowComparison (i : Bool) : (rawMoment ⁻¹' rawWindows i)≃ₜ(rawMoment ⁻¹' rawWindows i) where
  toFun x := ⟨(x.val.1+rawShift i,x.val.2),mem_univ _⟩
  invFun x := ⟨(x.val.1-rawShift i,x.val.2),mem_univ _⟩
  left_inv x := Subtype.ext (Prod.ext (add_sub_cancel_right x.val.1 (rawShift i)) rfl)
  right_inv x := Subtype.ext (Prod.ext (sub_add_cancel x.val.1 (rawShift i)) rfl)
  continuous_toFun :=
    ((((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

def rawComparison : ActualMomentOpenComparisons rawMoment rawMoment rawWindows :=
  ⟨rawWindowComparison,fun _ _↦rfl⟩

theorem rawMoment_continuous : Continuous rawMoment := continuous_snd
theorem rawWindows_isOpen (i : Bool) : IsOpen (rawWindows i) := isOpen_univ

/-- A genuinely nonidentity seam moves the first real coordinate by
two, fixes the original moment, and is natively smooth. -/
theorem raw_nonidentity_actual_moment_seam :
    let f := actualOpenMomentTransition rawMoment rawMoment rawWindows rawComparison false true
    ContMDiffOn 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ f (rawMoment ⁻¹' (rawWindows false∩rawWindows true)) ∧
      f (3,fun _↦1)=(5,fun _↦1) ∧ rawMoment (f (3,fun _↦1))=rawMoment (3,fun _↦1) := by
  let f := actualOpenMomentTransition rawMoment rawMoment rawWindows rawComparison false true
  refine ⟨?_,?_,actualOpenMomentTransition_moment_on rawMoment rawMoment rawWindows rawComparison
    false true (3,fun _↦1) ⟨mem_univ _,mem_univ _⟩⟩
  · apply actualOpenMomentTransition_contMDiffOn (E:=W) (F:=W) rawMoment rawMoment rawMoment_continuous rawMoment_continuous
      rawWindows rawWindows_isOpen rawComparison
    · intro i
      have h : ContDiff ℝ ∞ (fun w : W↦(w.1+rawShift i,w.2)) :=
        (contDiff_fst.add contDiff_const).prodMk contDiff_snd
      exact h.contMDiff.comp contMDiff_subtype_val
    · intro i
      have h : ContDiff ℝ ∞ (fun w : W↦(w.1-rawShift i,w.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      exact h.contMDiff.comp contMDiff_subtype_val
  · have h := actualOpenMomentTransition_apply_on_chart rawMoment rawMoment rawWindows rawComparison
      false true (3,fun _↦(1:ℝ)) (mem_univ _) (mem_univ _)
    change f (3+rawShift false,(fun _↦1))=(3+rawShift true,(fun _↦1)) at h
    norm_num [rawShift] at h
    exact h

end RawActualNativeMixedSeam

#print axioms CannasHarness.Chapter28ActualNativeMixedSeamConjugate.actualNativeMixedSeamChartWindow
#print axioms CannasHarness.Chapter28ActualNativeMixedSeamConjugate.exists_actualNativeMixedSeamConjugate
#print axioms CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties.actualOpenMomentTransition_contMDiffOn
#print axioms CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties.actualOpenMomentTransition_moment_on
#print axioms CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties.actualOpenMomentTransition_equivariant_on
#print axioms CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart.exists_actualNativeRelativePhase_of_markedMixedChart
#print axioms RawActualNativeMixedSeam.raw_nonidentity_actual_moment_seam
