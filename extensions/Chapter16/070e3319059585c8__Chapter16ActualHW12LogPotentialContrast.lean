import CannasHarness.Chapter16ActualHW12LogChartBranch
import CannasHarness.Chapter16ActualLocalPluriharmonicDifference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! The literal finite Euclidean square sum and affine transition
give the printed logarithmic change. The actual mixed derivative
of the composed potential equals the original on the nonzero-first
domain, using the explicit local holomorphic corrections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch16HW12Log
open Ch16ActualPotential Ch17ActualKahlerChart

variable {n : ℕ}
local notation "V" => HW12ChartCoord n

def hw12OriginalAffineTransition (z : V) (j : Fin (n+1)) : ℂ :=
  if j=0 then (z 0)⁻¹ else z j / z 0

theorem hw12OriginalAffineTransition_first (z : V) :
    hw12OriginalAffineTransition z 0 = (z 0)⁻¹ := by
  simp [hw12OriginalAffineTransition]

theorem hw12OriginalAffineTransition_tail (z : V) (j : Fin n) :
    hw12OriginalAffineTransition z j.succ = z j.succ / z 0 := by
  simp [hw12OriginalAffineTransition]

theorem hw12OriginalAffineTransition_smooth :
    ContDiffOn ℂ ∞ (hw12OriginalAffineTransition (n:=n)) (hw12NonzeroFirst n) := by
  have hC (j : Fin (n+1)) :
      ContDiffOn ℂ ∞ (fun z : V => z j) (hw12NonzeroFirst n) :=
    (hw12Coordinate j).contDiff.contDiffOn
  apply contDiffOn_pi.mpr
  intro j
  by_cases h : j=0
  · subst j
    simp only [hw12OriginalAffineTransition_first]
    exact (hC 0).inv (fun _ hz => hz)
  · simp only [hw12OriginalAffineTransition,h,if_false]
    exact (hC j).fun_div (hC 0) (fun _ hz => hz)

def hw12OriginalAffineSquareSum (z : V) : ℝ := ∑ j, Complex.normSq (z j)

def hw12OriginalAffinePotential (z : V) : ℝ := Real.log (hw12OriginalAffineSquareSum z + 1)

theorem hw12OriginalAffineDenominator_pos (z : V) : 0 < hw12OriginalAffineSquareSum z + 1 :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) zero_lt_one

theorem hw12OriginalAffineSquareSum_smooth :
    ContDiff ℝ ∞ (hw12OriginalAffineSquareSum (n:=n)) := by
  apply ContDiff.sum
  intro j _
  let Lj := (hw12Coordinate j).restrictScalars ℝ
  have hr : ContDiff ℝ ∞ (fun z : V => (z j).re) := (Complex.reCLM.comp Lj).contDiff
  have hi : ContDiff ℝ ∞ (fun z : V => (z j).im) := (Complex.imCLM.comp Lj).contDiff
  simpa only [Complex.normSq_apply] using (hr.mul hr).add (hi.mul hi)

theorem hw12OriginalAffinePotential_smooth : ContDiff ℝ ∞ (hw12OriginalAffinePotential (n:=n)) :=
  (hw12OriginalAffineSquareSum_smooth.add contDiff_const).log
    (fun z => (hw12OriginalAffineDenominator_pos z).ne')

theorem hw12OriginalAffineDenominator_change (z : V) (hz : z ∈ hw12NonzeroFirst n) :
    hw12OriginalAffineSquareSum (hw12OriginalAffineTransition z) + 1 =
      (hw12OriginalAffineSquareSum z + 1) / ‖z 0‖ ^ 2 := by
  have h0 : Complex.normSq (z 0) ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hrest :
      (∑ j : Fin n, Complex.normSq (hw12OriginalAffineTransition z j.succ)) =
        (∑ j : Fin n, Complex.normSq (z j.succ)) / Complex.normSq (z 0) := by
    simp only [hw12OriginalAffineTransition_tail,Complex.normSq_div,Finset.sum_div]
  unfold hw12OriginalAffineSquareSum
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,hrest,hw12OriginalAffineTransition_first,
    Complex.normSq_inv,Complex.sq_norm]
  field_simp
  ring

theorem hw12OriginalAffinePotential_change (z : V) (hz : z ∈ hw12NonzeroFirst n) :
    hw12OriginalAffinePotential (hw12OriginalAffineTransition z) =
      hw12OriginalAffinePotential z + hw12RealLogCorrection z := by
  have hn : ‖z 0‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  simp only [hw12OriginalAffinePotential,hw12RealLogCorrection,hw12OriginalAffineDenominator_change z hz]
  rw [Real.log_div (hw12OriginalAffineDenominator_pos z).ne' hn,Real.log_div one_ne_zero hn,
    Real.log_one,zero_sub,sub_eq_add_neg]

theorem hw12OriginalLogHolomorphicOn (p : V) (hp : p ∈ hw12NonzeroFirst n) :
    DifferentiableOn ℂ (fun z => (-2 : ℂ) * hw12LocalLog p z) (hw12LocalLogDomain p) := by
  intro z hz
  exact ((hw12LocalLog_hasFDerivAt p z hp hz).const_mul (-2 : ℂ))
    |>.differentiableAt |>.differentiableWithinAt

theorem hw12OriginalAffineRealPotentialTensor_equal (z : V) (hz : z ∈ hw12NonzeroFirst n) :
    potentialTrueRealTwoForm (hw12OriginalAffinePotential ∘ hw12OriginalAffineTransition) z =
      potentialTrueRealTwoForm hw12OriginalAffinePotential z := by
  let U := hw12NonzeroFirst n
  let F : V → ℝ := hw12OriginalAffinePotential ∘ hw12OriginalAffineTransition
  let G : V → ℝ := hw12OriginalAffinePotential
  have hU : IsOpen U := hw12NonzeroFirst_open
  have hF : ContDiffOn ℝ ∞ F U :=
    hw12OriginalAffinePotential_smooth.comp_contDiffOn
      (hw12OriginalAffineTransition_smooth.restrict_scalars ℝ)
  have hG : ContDiffOn ℝ ∞ G U := hw12OriginalAffinePotential_smooth.contDiffOn
  have hc : potentialTrueDCClosed (F-G) U := by
    intro p hp
    let W := hw12LocalLogDomain p
    let L : V → ℂ := fun w => (-2 : ℂ) * hw12LocalLog p w
    have hW : IsOpen W := hw12LocalLogDomain_open p
    have hpW : p ∈ W := hw12LocalLogDomain_center p hp
    have hWU : W ⊆ U := fun x hx => hw12LocalLogDomain_nonzero p x hx
    have hL : DifferentiableOn ℂ L W := hw12OriginalLogHolomorphicOn p hp
    have he (w : V) (hw : w ∈ W) : (L w).re = (F-G) w := by
      change ((-2 : ℂ) * hw12LocalLog p w).re = F w-G w
      have h := hw12OriginalAffinePotential_change w (hWU hw)
      change F w = G w + hw12RealLogCorrection w at h
      rw [h,hw12RealLogCorrection_eval,Complex.mul_re,hw12LocalLog_real p w hp hw]
      norm_num
    exact (potentialTrueDCClosed_of_holomorphic_realPart hW hL
      ((hF.sub hG).mono hWU) he) p hpW
  exact (potentialTrueRealTwoForm_eq_iff_difference_closed hU hF hG).mpr hc z hz

theorem hw12OriginalAffinePartialDbar_equal (z u v : V) (hz : z ∈ hw12NonzeroFirst n) :
    potentialTruePartialDbarValue (hw12OriginalAffinePotential ∘ hw12OriginalAffineTransition) z u v =
      potentialTruePartialDbarValue hw12OriginalAffinePotential z u v := by
  have hF : ContDiffOn ℝ ∞ (hw12OriginalAffinePotential ∘ hw12OriginalAffineTransition)
      (hw12NonzeroFirst n) := hw12OriginalAffinePotential_smooth.comp_contDiffOn
        (hw12OriginalAffineTransition_smooth.restrict_scalars ℝ)
  apply mul_left_cancel₀ (show (Complex.I/2 : ℂ) ≠ 0 from div_ne_zero Complex.I_ne_zero (by norm_num))
  rw [potentialTruePartialDbar_normalization hw12NonzeroFirst_open hF hz,
    potentialTruePartialDbar_normalization hw12NonzeroFirst_open
      hw12OriginalAffinePotential_smooth.contDiffOn hz,
    hw12OriginalAffineRealPotentialTensor_equal z hz]

#print axioms hw12OriginalAffineTransition_first
#print axioms hw12OriginalAffineTransition_tail
#print axioms hw12OriginalAffineTransition_smooth
#print axioms hw12OriginalAffineDenominator_pos
#print axioms hw12OriginalAffineSquareSum_smooth
#print axioms hw12OriginalAffinePotential_smooth
#print axioms hw12OriginalAffineDenominator_change
#print axioms hw12OriginalAffinePotential_change
#print axioms hw12OriginalLogHolomorphicOn
#print axioms hw12OriginalAffineRealPotentialTensor_equal
#print axioms hw12OriginalAffinePartialDbar_equal

end CannasHarness.Ch16HW12Log
