import CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28ActualRelativeMomentTorusConnection
open CannasHarness.Chapter28ActualCirclePhaseIntervalTransport
open CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport

namespace RawActualTorusConnection

theorem actual_rotating_circle_curve (t : ℝ) :
    HasDerivAt (fun y=>(Circle.exp y:ℂ)) (Complex.I*(Circle.exp t:ℂ)) t := by
  have h : HasDerivAt (fun y : ℝ => (y:ℂ)*Complex.I) Complex.I t := by
    have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa only [Function.comp_apply,id_eq,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      h'.mul_const Complex.I
  simpa only [Circle.coe_exp,mul_comm Complex.I] using h.cexp

theorem actual_rotation_transport_endpoints :
    Circle.exp 1=Circle.exp 0*Circle.exp (∫ _t in (0:ℝ)..1, (1:ℝ)) := by
  apply actualCirclePhase_interval_transport Circle.exp (fun _ => (1:ℝ)) zero_le_one
      Circle.exp.continuous.continuousOn continuousOn_const
  intro t _ht
  simpa only [Complex.ofReal_one,one_mul] using actual_rotating_circle_curve t

example (S : Set ℝ) (a b : ℝ→Circle) :
    ∀ t, UniqueDiffWithinAt ℝ S t →
      DifferentiableWithinAt ℝ (fun y=>(a y:ℂ)) S t →
      DifferentiableWithinAt ℝ (fun y=>(b y:ℂ)) S t →
      actualNativePhaseLogWithin S (fun y=>a y*b y) t =
        actualNativePhaseLogWithin S a t+actualNativePhaseLogWithin S b t :=
  actualNativePhaseLogWithin_mul S a b

example (S U : Set ℝ) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U)
    (z : ℝ→Circle) (hz : ContDiffOn ℝ ∞ (fun x=>(z x:ℂ)) (S∩U))
    (p v a b : ℝ) (hab : a≤b) (hγ : MapsTo (actualMomentAffinePath p v) (Icc a b) (S∩U)) :
    z (actualMomentAffinePath p v b)=z (actualMomentAffinePath p v a) *
      Circle.exp (2*Real.pi*∫ t in a..b,actualNativePhaseLogWithin S z (actualMomentAffinePath p v t) v) :=
  actualRelativeCirclePhase_along_segment S U hS hU z hz p v hab hγ

end RawActualTorusConnection

#print axioms CannasHarness.Chapter28ActualCirclePhaseIntervalTransport.actualCircleCurve_tangent
#print axioms CannasHarness.Chapter28ActualCirclePhaseIntervalTransport.actualCirclePhase_interval_transport
#print axioms CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative.actualNativePhaseLogWithin
#print axioms CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative.actualNativePhaseLogWithin_congr
#print axioms CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative.actualNativePhaseLogWithin_mul
#print axioms CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative.actualNativePhaseLogWithin_smooth
#print axioms CannasHarness.Chapter28ActualRelativeMomentTorusConnection.actualPhaseTransitionDifferential
#print axioms CannasHarness.Chapter28ActualRelativeMomentTorusConnection.actualPhaseTransitionDifferential_smooth
#print axioms CannasHarness.Chapter28ActualRelativeMomentTorusConnection.actualPhaseTransitionDifferential_cocycle
#print axioms CannasHarness.Chapter28ActualRelativeMomentTorusConnection.actualMomentPhaseConnectionForms
#print axioms CannasHarness.Chapter28ActualRelativeMomentTorusConnection.exists_actual_moment_phase_connection_forms
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualMomentAffinePath
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualMomentAffinePath_hasDerivAt
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualMomentAffinePath_continuous
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualRelativeCirclePhase_along_segment
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualRelativeConnectionTransport
#print axioms CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport.actualRelativeConnectionTransport_change_chart
#print axioms RawActualTorusConnection.actual_rotating_circle_curve
#print axioms RawActualTorusConnection.actual_rotation_transport_endpoints
