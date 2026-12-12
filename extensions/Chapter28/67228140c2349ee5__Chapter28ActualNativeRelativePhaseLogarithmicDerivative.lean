import CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual within logarithmic derivative in book period-one units,
defined without a global argument or a selected branch. -/
def actualNativePhaseLogWithin (S : Set E) (a : E→Circle) (x : E) : E→L[ℝ]ℝ :=
  actualPeriodOneAngleDifferential (a x : ℂ) (fderivWithin ℝ (fun y=>(a y:ℂ)) S x)

theorem actualNativePhaseLogWithin_congr {S : Set E} {a b : E→Circle} {x : E}
    (hx : x∈S) (h : a=ᶠ[𝓝[S] x] b) :
    actualNativePhaseLogWithin S a x=actualNativePhaseLogWithin S b x := by
  have hC : (fun y=>(a y:ℂ))=ᶠ[𝓝[S] x] (fun y=>(b y:ℂ)) :=
    h.mono (fun _ hy=>congrArg (fun u : Circle=>(u:ℂ)) hy)
  unfold actualNativePhaseLogWithin
  rw [h.self_of_nhdsWithin hx,hC.fderivWithin_eq_of_mem hx]

/-- Genuine product rule on the unchanged relative domain. The
nontrivial angle normalization and no extra branch dependency are
retained for each actual circle-valued factor. -/
theorem actualNativePhaseLogWithin_mul
    (S : Set E) (a b : E→Circle) (x : E) (hS : UniqueDiffWithinAt ℝ S x)
    (ha : DifferentiableWithinAt ℝ (fun y=>(a y:ℂ)) S x)
    (hb : DifferentiableWithinAt ℝ (fun y=>(b y:ℂ)) S x) :
    actualNativePhaseLogWithin S (fun y=>a y*b y) x=
      actualNativePhaseLogWithin S a x+actualNativePhaseLogWithin S b x := by
  let A := fderivWithin ℝ (fun y=>(a y:ℂ)) S x
  let B := fderivWithin ℝ (fun y=>(b y:ℂ)) S x
  have hd : fderivWithin ℝ (fun y=>(a y:ℂ)*(b y:ℂ)) S x =
      (a x:ℂ) • B+(b x:ℂ) • A := fderivWithin_fun_mul hS ha hb
  apply ContinuousLinearMap.ext
  intro v
  simp only [actualNativePhaseLogWithin,actualPeriodOneAngleDifferential_apply,Circle.coe_mul,_root_.add_apply]
  rw [hd]
  have hAlg : ((a x:ℂ)*(b x:ℂ))⁻¹*((a x:ℂ)*B v+(b x:ℂ)*A v) =
      (a x:ℂ)⁻¹*A v+(b x:ℂ)⁻¹*B v := by
    have haa : (a x:ℂ)≠0 := Circle.coe_ne_zero _
    have hbb : (b x:ℂ)≠0 := Circle.coe_ne_zero _
    rw [mul_inv_rev]
    field_simp [haa,hbb]; ring
  change (((a x:ℂ)*(b x:ℂ))⁻¹*((a x:ℂ)*B v+(b x:ℂ)*A v)).im/(2*Real.pi) =
    ((a x:ℂ)⁻¹*A v).im/(2*Real.pi)+((b x:ℂ)⁻¹*B v).im/(2*Real.pi)
  rw [hAlg,Complex.add_im,add_div]

/-- Genuine C∞ of the logarithmic differential as a continuous
linear-map valued field, even on the relative boundary. -/
theorem actualNativePhaseLogWithin_smooth
    (S U : Set E) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (a : E→Circle)
    (ha : ContDiffOn ℝ ∞ (fun y=>(a y:ℂ)) (S∩U)) :
    ContDiffOn ℝ ∞ (actualNativePhaseLogWithin S a) (S∩U) := by
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ (fun y=>(a y:ℂ)) S) (S∩U) :=
    (ha.fderivWithin (hS.inter hU) (by simp : ∞+1≤(∞:ℕ∞ω))).congr
      (fun x hx=>(fderivWithin_inter (hU.mem_nhds hx.2)).symm)
  have hA : ContDiffOn ℝ ∞ (fun y=>(a y:ℂ)⁻¹) (S∩U) := by
    refine (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn ha).congr ?_
    intro y _hy
    exact (Circle.coe_inv (a y)).symm.trans (Circle.coe_inv_eq_conj (a y))
  have hB := hA.smul hD
  let T : (E→L[ℝ]ℂ)→L[ℝ](E→L[ℝ]ℝ) := (ContinuousLinearMap.compL ℝ E ℂ ℝ) Complex.imCLM
  exact (T.contDiff.comp_contDiffOn hB).const_smul ((2*Real.pi)⁻¹:ℝ)

end CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
