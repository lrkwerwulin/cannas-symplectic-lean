import CannasHarness.Chapter27ActualSmoothIntervalAverage
import Mathlib.Analysis.Calculus.Deriv.Prod
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28SmoothAxisDivision
open CannasHarness.Ch27MorseTaylor

variable {X V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Actual parameterized Hadamard quotient, defined without division
at r=0. The subsequent derivative and factorization are native. -/
def axisDerivativeAverage (f : X×ℝ→V) (z : X×ℝ) : V :=
  ∫t : ℝ in 0..1, (fderiv ℝ f (z.1,t*z.2)) (0,1)

private theorem axis_scale_mem {a r t : ℝ} (ha : a∈Ioo (-r) r) (ht : t∈Icc (0:ℝ) 1) :
    t*a∈Ioo (-r) r := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)).trans_lt (by
    simpa only [one_mul] using abs_lt.mpr ha)

/-- The literal integral of the partial derivative is ACTUALLY smooth
on the original open product, including the entire r=0 parameter wall. -/
theorem axisDerivativeAverage_contDiffOn (f : X×ℝ→V)
    (U : Set X) (hU : IsOpen U) (r : ℝ) (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r)) :
    ContDiffOn ℝ ∞ (axisDerivativeAverage f) (U×ˢIoo (-r) r) := by
  let W : Set (X×ℝ) := U×ˢIoo (-r) r
  have hW : IsOpen W := hU.prod isOpen_Ioo
  let C : (X×ℝ)×ℝ→X×ℝ := fun w↦(w.1.1,w.2*w.1.2)
  let O := C ⁻¹' W
  have hc : ContDiff ℝ ∞ C := by dsimp [C];fun_prop
  have hO : IsOpen O := hW.preimage hc.continuous
  let G : (X×ℝ)×ℝ→V := fun w↦fderiv ℝ f (C w) (0,1)
  have hG : ContDiffOn ℝ ∞ G O :=
    (ContinuousLinearMap.apply ℝ V ((0,1):X×ℝ)).contDiff.comp_contDiffOn
      ((hf.fderiv_of_isOpen hW (by simp)).comp hc.contDiffOn (fun _ h↦h))
  exact actual_interval_average_contDiffOn G O hO hG W hW
    (fun z hz t ht↦⟨hz.1,axis_scale_mem hz.2 ht⟩)

/-- Genuine signed factorization by the transverse real coordinate,
including r=0, from the native line FTC. -/
theorem axisDerivativeAverage_factor (f : X×ℝ→V)
    (U : Set X) (hU : IsOpen U) (r : ℝ)
    (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r))
    (hzero : ∀x∈U,f (x,0)=0) (z : X×ℝ) (hz : z∈U×ˢIoo (-r) r) :
    f z=z.2•axisDerivativeAverage f z := by
  let W : Set (X×ℝ) := U×ˢIoo (-r) r
  have hW : IsOpen W := hU.prod isOpen_Ioo
  let C : ℝ→X×ℝ := fun t↦(z.1,t*z.2)
  let G : ℝ→V := fun t↦(fderiv ℝ f (C t)) (0,1)
  have hs : MapsTo C (Icc (0:ℝ) 1) W := fun _ ht↦⟨hz.1,axis_scale_mem hz.2 ht⟩
  have hC : ContDiff ℝ ∞ C := by dsimp [C];fun_prop
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have hG : ContinuousOn G (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ V ((0,1):X×ℝ)).continuous.comp_continuousOn
      (hD.continuousOn.comp hC.continuous.continuousOn hs)
  have hline (t : ℝ) : HasDerivAt C (0,z.2) t := by
    unfold C
    have ha : HasDerivAt (fun _ : ℝ↦z.1) (0:X) t := hasDerivAt_const (c:=z.1) (x:=t)
    have hb : HasDerivAt (fun u : ℝ↦u*z.2) z.2 t := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id t).mul_const z.2
    exact HasDerivAt.prodMk ha hb
  have hd (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (f∘C) (z.2•G t) t := by
    have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hdiff := ((hf.contDiffAt (hW.mem_nhds (hs ht'))).differentiableAt (by simp)).hasFDerivAt
    have hx := hdiff.comp_hasDerivAt t (hline t)
    have he : ((0,z.2):X×ℝ)=z.2•((0,1):X×ℝ) := by ext <;> simp [smul_eq_mul]
    rw [he,map_smul] at hx
    exact hx
  have hi : IntervalIntegrable (fun t↦z.2•G t) volume 0 1 :=
    (continuousOn_const.smul hG).intervalIntegrable_of_Icc zero_le_one
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have ha : (f∘C) 0=0 := by simpa only [Function.comp_apply,C,zero_mul] using hzero z.1 hz.1
  have hb : (f∘C) 1=f z := by simp [C]
  rw [intervalIntegral.integral_smul,ha,hb,sub_zero] at hEq
  exact hEq.symm

/-- For odd input, the actual smooth Hadamard quotient is EVEN. This
recovers the radial parity needed before descending to squared radii. -/
theorem axisDerivativeAverage_even_of_odd (f : X×ℝ→V)
    (U : Set X) (hU : IsOpen U) (r : ℝ)
    (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r))
    (hzero : ∀x∈U,f (x,0)=0)
    (hOdd : ∀x∈U,∀s∈Ioo (-r) r,f (x,-s)= -f (x,s))
    (x : X) (hx : x∈U) (s : ℝ) (hs : s∈Ioo (-r) r) :
    axisDerivativeAverage f (x,-s)=axisDerivativeAverage f (x,s) := by
  by_cases hz : s=0
  · simp [hz]
  · have hns : -s∈Ioo (-r) r := abs_lt.mp (by simpa only [abs_neg] using abs_lt.mpr hs)
    have hP := axisDerivativeAverage_factor f U hU r hf hzero (x,s) ⟨hx,hs⟩
    have hN := axisDerivativeAverage_factor f U hU r hf hzero (x,-s) ⟨hx,hns⟩
    have h := hOdd x hx s hs
    rw [hN,hP] at h
    change (-s)•axisDerivativeAverage f (x,-s)= -(s•axisDerivativeAverage f (x,s)) at h
    rw [neg_smul,neg_inj] at h
    have he := congrArg (fun z : V↦s⁻¹•z) h
    simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using he
end CannasHarness.Chapter28SmoothAxisDivision
