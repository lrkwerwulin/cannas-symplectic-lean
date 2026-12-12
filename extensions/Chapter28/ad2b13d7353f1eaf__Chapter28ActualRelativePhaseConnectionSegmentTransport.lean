import CannasHarness.Chapter28ActualRelativeMomentTorusConnection
import CannasHarness.Chapter28ActualCirclePhaseIntervalTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28ActualRelativeMomentTorusConnection
open CannasHarness.Chapter28ActualCirclePhaseIntervalTransport
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualMomentAffinePath (p v : E) (t : ℝ) : E := p+t • v

theorem actualMomentAffinePath_hasDerivAt (p v : E) (t : ℝ) :
    HasDerivAt (actualMomentAffinePath p v) v t := by
  change HasDerivAt (fun s : ℝ => p+s • v) v t
  simpa only [actualMomentAffinePath,id,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p

theorem actualMomentAffinePath_continuous (p v : E) :
    Continuous (actualMomentAffinePath p v) := continuous_const.add (continuous_id.smul continuous_const)

/-- Exact phase transport of the original circle phase along a true
affine path lying on the same relative chart domain. In particular
the exponent is an actual fderivWithin logarithmic integral, with
the correct 2π calibration even when the segment lies on a face. -/
theorem actualRelativeCirclePhase_along_segment
    (S U : Set E) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U)
    (g : E→Circle) (hg : ContDiffOn ℝ ∞ (fun x=>(g x:ℂ)) (S∩U))
    (p v : E) {a b : ℝ} (hab : a≤b) (hγ : MapsTo (actualMomentAffinePath p v) (Icc a b) (S∩U)) :
    g (actualMomentAffinePath p v b)=g (actualMomentAffinePath p v a) *
      Circle.exp (2*Real.pi*∫ t in a..b,actualNativePhaseLogWithin S g (actualMomentAffinePath p v t) v) := by
  let γ := actualMomentAffinePath p v
  let w (t:ℝ) := actualNativePhaseLogWithin S g (γ t) v
  have hgc : ContinuousOn g (S∩U) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuousOn_iff_continuous_restrict.mp hg.continuousOn).subtype_mk (fun x=>(g x).property)
  have hW : ContinuousOn w (Icc a b) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      ((actualNativePhaseLogWithin_smooth S U hS hU g hg).continuousOn.comp
        (actualMomentAffinePath_continuous p v).continuousOn hγ)
  have hZ := actualCirclePhase_interval_transport (g ∘ γ) (fun t => 2*Real.pi*w t) hab
    (hgc.comp (actualMomentAffinePath_continuous p v).continuousOn hγ)
    (continuousOn_const.mul hW) ?_
  · simpa only [Function.comp_apply,w,γ,intervalIntegral.integral_const_mul] using hZ
  · intro t ht
    have ht' := hγ (Ioo_subset_Icc_self ht)
    have hDiff : DifferentiableWithinAt ℝ (fun x=>(g x:ℂ)) S (γ t) := by
      have hRel : S∩U∈𝓝[S] (γ t) := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht'.2)] with y hys hyu
        exact ⟨hys,hyu⟩
      exact ((hg _ ht').mono_of_mem_nhdsWithin hRel).differentiableWithinAt (by simp)
    have hMaps : MapsTo γ (Icc a b) S := hγ.mono_right inter_subset_left
    have hC := hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt t
      (actualMomentAffinePath_hasDerivAt p v t).hasDerivWithinAt hMaps
    have hCt := hC.hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hV := actualCircleCurve_tangent (g ∘ γ) t _ hCt
    apply hCt.congr_deriv
    have hW2 : 2*Real.pi*w t =
        (((g (γ t):ℂ)⁻¹*(fderivWithin ℝ (fun x=>(g x:ℂ)) S (γ t)) v).im) := by
      unfold w actualNativePhaseLogWithin
      rw [actualPeriodOneAngleDifferential_apply]
      field_simp [Real.pi_ne_zero]
    rw [hW2]
    exact hV

/-- Literal one-piece connection transport in a chart, in the original
period-one Circle. -/
def actualRelativeConnectionTransport (A : E→(E→L[ℝ]ℝ)) (p v : E) (a b : ℝ) : Circle :=
  Circle.exp (2*Real.pi*∫ t in a..b,A (actualMomentAffinePath p v t) v)

/-- Necessary exact switching identity for finite radial transport.
Both coverings are evaluated on the SAME real segment in the true
relative overlap. The original endpoint phase is the transition
factor; no period or lift choice enters. -/
theorem actualRelativeConnectionTransport_change_chart
    (S U V : Set E) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (hV : IsOpen V)
    (g : E→Circle) (hg : ContDiffOn ℝ ∞ (fun x=>(g x:ℂ)) ((S∩U)∩V))
    (A B : E→(E→L[ℝ]ℝ))
    (hA : ContDiffOn ℝ ∞ A (S∩U))
    (hChange : ∀ x∈(S∩U)∩V,B x-A x=actualNativePhaseLogWithin S g x)
    (p v : E) {a b : ℝ} (hab : a≤b)
    (hγ : MapsTo (actualMomentAffinePath p v) (Icc a b) ((S∩U)∩V)) :
    actualRelativeConnectionTransport B p v a b * g (actualMomentAffinePath p v a) =
      g (actualMomentAffinePath p v b) * actualRelativeConnectionTransport A p v a b := by
  let γ := actualMomentAffinePath p v
  let f (t:ℝ) := A (γ t) v
  let d (t:ℝ) := actualNativePhaseLogWithin S g (γ t) v
  have hγ' : MapsTo γ (Icc a b) (S∩(U∩V)) := by simpa only [inter_assoc] using hγ
  have hg' : ContDiffOn ℝ ∞ (fun x=>(g x:ℂ)) (S∩(U∩V)) := by simpa only [inter_assoc] using hg
  have hE := actualRelativeCirclePhase_along_segment S (U∩V) hS (hU.inter hV) g hg' p v hab hγ'
  have hf : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hA.continuousOn.comp (actualMomentAffinePath_continuous p v).continuousOn (hγ.mono_right inter_subset_left))
  have hd : ContinuousOn d (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      ((actualNativePhaseLogWithin_smooth S (U∩V) hS (hU.inter hV) g hg').continuousOn.comp
        (actualMomentAffinePath_continuous p v).continuousOn hγ')
  have hInt : (∫ t in a..b,B (γ t) v)=(∫ t in a..b,f t)+(∫ t in a..b,d t) := by
    have hEq : (∫ t in a..b,B (γ t) v) = ∫ t in a..b,(f t+d t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      have hx := congrArg (fun F : E→L[ℝ]ℝ=>F v) (hChange (γ t) (hγ ht))
      change B (γ t) v-f t=d t at hx
      linarith only [hx]
    rw [hEq,intervalIntegral.integral_add hf.intervalIntegrable hd.intervalIntegrable]
  change Circle.exp (2*Real.pi*(∫ t in a..b,B (γ t) v))*g (γ a) =
    g (γ b)*Circle.exp (2*Real.pi*∫ t in a..b,f t)
  rw [hInt,mul_add,Circle.exp_add,hE]
  change (Circle.exp (2*Real.pi*∫ t in a..b,f t)*Circle.exp (2*Real.pi*∫ t in a..b,d t))*g (γ a) =
    (g (γ a)*Circle.exp (2*Real.pi*∫ t in a..b,d t))*Circle.exp (2*Real.pi*∫ t in a..b,f t)
  ac_rfl

end CannasHarness.Chapter28ActualRelativePhaseConnectionSegmentTransport
