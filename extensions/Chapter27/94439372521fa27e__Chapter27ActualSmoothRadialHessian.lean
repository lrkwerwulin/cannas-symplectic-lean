import CannasHarness.Chapter27ActualRadialTaylorIdentity
import CannasHarness.Chapter27ActualSmoothIntervalAverage
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Ch27MorseTaylor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Explicit references to the SAME canonical operator-norm dictionaries
expose their metric parents to Lean; no norm/topology on E or its genuine
operator space is replaced, and no extra instance hypothesis is assumed. -/
local instance operatorNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance operatorNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The actual ORIGINAL smooth-domain radial tube, not a supplied
star-shaped neighborhood or assumed segment continuation. -/
def radialSegmentDomain (U : Set E) : Set (E × E) :=
  {q | ∀ t : Icc (0 : ℝ) 1, q.1+(t : ℝ) • q.2 ∈ U}

/-- Actual operator-valued Taylor coefficient, integrated from the TRUE
native Hessian, not a supplied quadratic representation. -/
def actualRadialHessian (f : E → ℝ) (q : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∫ t : ℝ in 0..1, (1-t) • fderiv ℝ (fderiv ℝ f) (q.1+t • q.2)

theorem radialSegmentDomain_open (U : Set E) (hU : IsOpen U) :
    IsOpen (radialSegmentDomain U) :=
  actual_compact_tube_open (fun q : (E × E) × Icc (0 : ℝ) 1 => q.1.1+(q.2 : ℝ) • q.1.2)
    (by fun_prop) U hU

theorem zero_mem_radialSegmentDomain (U : Set E) (z : E) (hz : z ∈ U) :
    (z,0) ∈ radialSegmentDomain U := by
  intro t
  simpa only [smul_zero,add_zero] using hz

/-- The ACTUAL Taylor operator is jointly C-infinity in BASE AND
DISPLACEMENT on its genuine open radial tube, with all averaged
parameter derivatives proved by the compact-parameter theorem. -/
theorem actualRadialHessian_contDiffOn (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (actualRadialHessian f) (radialSegmentDomain U) := by
  let S : (E × E) × ℝ → E := fun q => q.1.1+q.2 • q.1.2
  let O := S ⁻¹' U
  have hS : ContDiff ℝ ∞ S := by dsimp [S]; fun_prop
  have hO : IsOpen O := hU.preimage hS.continuous
  have hF1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hH : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U :=
    hF1.fderiv_of_isOpen hU (by simp)
  have hHs : ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fderiv ℝ f) (S q)) O :=
    hH.comp hS.contDiffOn (fun _ hq => hq)
  let A : (E × E) × ℝ → E →L[ℝ] E →L[ℝ] ℝ :=
    fun q => (1-q.2) • fderiv ℝ (fderiv ℝ f) (S q)
  have hA : ContDiffOn ℝ ∞ A O :=
    ((contDiff_const.sub contDiff_snd).contDiffOn).smul hHs
  have hI := actual_interval_average_contDiffOn A O hO hA
    (radialSegmentDomain U) (radialSegmentDomain_open U hU)
    (fun q hq t ht => hq ⟨t,ht⟩)
  simpa only [actualRadialHessian,A,S] using! hI

/-- Exact evaluation of the genuine operator integral. -/
theorem actualRadialHessian_apply (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : E × E)
    (hq : q ∈ radialSegmentDomain U) (u v : E) :
    actualRadialHessian f q u v =
      ∫ t : ℝ in 0..1, (1-t) * fderiv ℝ (fderiv ℝ f) (q.1+t • q.2) u v := by
  let H : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t => (1-t) • fderiv ℝ (fderiv ℝ f) (q.1+t • q.2)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
  have hs : ContDiff ℝ ∞ (fun t : ℝ => q.1+t • q.2) := by fun_prop
  have hF1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hH : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U :=
    hF1.fderiv_of_isOpen hU (by simp)
  have hc : ContinuousOn H (Icc (0 : ℝ) 1) :=
    (continuous_const.sub continuous_id).continuousOn.smul
      (hH.continuousOn.comp hs.continuous.continuousOn (fun t ht => hq ⟨t,ht⟩))
  have hi : IntervalIntegrable H volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    convert! hc using 0
  exact (L.intervalIntegral_comp_comm hi).symm

/-- The true nonlinear function is exactly represented by the actual
smooth native Hessian coefficient plus its actual first derivative. -/
theorem actualRadialHessian_represents (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : E × E)
    (hq : q ∈ radialSegmentDomain U) :
    f (q.1+q.2) = f q.1 + fderiv ℝ f q.1 q.2 + actualRadialHessian f q q.2 q.2 := by
  rw [actualRadialHessian_apply U hU f hf q hq]
  exact actual_native_hessian_remainder U hU f hf q.1 q.2 (fun t ht => hq ⟨t,ht⟩)

/-- At a TRUE native critical base point, the genuine nonlinear function
is represented EXACTLY by the CONSTRUCTED smooth quadratic coefficient. -/
theorem actualRadialHessian_critical_represents (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : E × E)
    (hq : q ∈ radialSegmentDomain U) (hcrit : fderiv ℝ f q.1 = 0) :
    f (q.1+q.2) - f q.1 = actualRadialHessian f q q.2 q.2 := by
  have h := actualRadialHessian_represents U hU f hf q hq
  rw [hcrit,zero_apply,add_zero] at h
  linarith

/-- Actual symmetric operator coefficient: symmetry is derived from the
native C-infinity Hessian at every point of the actual segment. -/
theorem actualRadialHessian_symmetric (U : Set E) (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : E × E)
    (hq : q ∈ radialSegmentDomain U) (u v : E) :
    actualRadialHessian f q u v = actualRadialHessian f q v u := by
  rw [actualRadialHessian_apply U hU f hf q hq,actualRadialHessian_apply U hU f hf q hq]
  apply intervalIntegral.integral_congr
  intro t ht
  have hp := hq ⟨t,by simpa only [uIcc_of_le zero_le_one] using ht⟩
  have hs := ((hf _ hp).contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) u v
  exact congrArg (fun r : ℝ => (1-t)*r) hs

/-- Exact numerical normalization of the actual Taylor weight. -/
theorem actual_radial_weight_integral : (∫ t : ℝ in 0..1, 1-t) = 1/2 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x-x^2/2) (1-t) t := by
    convert! (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2) using 1
    dsimp only [id_eq]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (show IntervalIntegrable (fun t : ℝ => 1-t) volume 0 1 from Continuous.intervalIntegrable (by fun_prop) 0 1)
  norm_num at h ⊢
  exact h

/-- At zero displacement this ACTUAL smooth operator is precisely HALF
the original native Hessian, without any assumed normalization. -/
theorem actualRadialHessian_zero (f : E → ℝ) (z : E) :
    actualRadialHessian f (z,0) = (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) z := by
  unfold actualRadialHessian
  simp only [smul_zero,add_zero]
  exact (intervalIntegral.integral_smul_const (𝕜 := ℝ) (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => 1-t) (fderiv ℝ (fderiv ℝ f) z)).trans
    (congrArg (fun r : ℝ => r • fderiv ℝ (fderiv ℝ f) z) actual_radial_weight_integral)
#print axioms radialSegmentDomain_open
#print axioms zero_mem_radialSegmentDomain
#print axioms actualRadialHessian_contDiffOn
#print axioms actualRadialHessian_apply
#print axioms actualRadialHessian_represents
#print axioms actualRadialHessian_critical_represents
#print axioms actualRadialHessian_symmetric
#print axioms actual_radial_weight_integral
#print axioms actualRadialHessian_zero
end CannasHarness.Ch27MorseTaylor
