import CannasHarness.Chapter11HoferNativeCRInteriorUniformMollification

/-! Variable continuous multipliers with a genuine uniform error
preserve strong local L² convergence on the same ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19600000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_ball_bounded_operator_L2_square
    (p : P) (γ : ℝ) (A : P→O) (hA : ContinuousOn A (closedBall p γ))
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p γ))) (M : ℝ)
    (hM : ∀ z∈ball p γ,‖A z‖≤M) :
    MemLp (fun z=>A z (q z)) 2 (Measure.restrict ν (ball p γ)) ∧
      (∫ z in ball p γ,‖A z (q z)‖^2 ∂ν)≤M^2*(∫ z in ball p γ,‖q z‖^2 ∂ν) := by
  let μ := Measure.restrict ν (ball p γ)
  have hA' : AEStronglyMeasurable A μ := (hA.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hB : ∀ᵐ z ∂μ,‖A z‖≤M := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=γ))] with z hz
    exact hM z hz
  have hm := native_hofer_CR_bounded_operator_memLp_two μ A q hq hA' M hB
  have hi := MemLp.integrable_norm_pow (p:=2) hq (by decide)
  refine ⟨hm,?_⟩
  change (∫ z,‖A z (q z)‖^2 ∂μ)≤M^2*(∫ z,‖q z‖^2 ∂μ)
  rw [←integral_const_mul]
  apply integral_mono_ae (MemLp.integrable_norm_pow (p:=2) hm (by decide)) (hi.const_mul _)
  filter_upwards [hB] with z hz
  have he := ((A z).le_opNorm (q z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  change ‖A z (q z)‖^2≤M^2*‖q z‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (mul_pow _ _ _)

theorem native_hofer_CR_uniform_variable_multiplier_strong_L2
    (p : P) (γ : ℝ) (A : P→O) (Aₙ : ℕ→P→O)
    (hA : ContinuousOn A (closedBall p γ)) (hAₙ : ∀ n,ContinuousOn (Aₙ n) (closedBall p γ))
    (d : ℕ→ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hClose : ∀ n,∀ z∈closedBall p γ,‖Aₙ n z-A z‖≤d n)
    (g : ℕ→P→W) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p γ)))
    (h : NativeHoferCRLocalStrongL2 (ball p γ) g q) :
    NativeHoferCRLocalStrongL2 (ball p γ) (fun n z=>Aₙ n z (g n z)) (fun z=>A z (q z)) := by
  let S := ball p γ
  let μ := Measure.restrict ν S
  let f := fun n z=>Aₙ n z ((g n-q) z)
  let e := fun n z=>(Aₙ n z-A z) (q z)
  obtain ⟨c,hc⟩ := (isCompact_closedBall p γ).exists_bound_of_continuousOn (f:=A) hA
  have hBd (n : ℕ) (z : P) (hz : z∈S) : ‖Aₙ n z‖≤c+d n := by
    have he : Aₙ n z=(Aₙ n z-A z)+A z := (sub_add_cancel ..).symm
    calc
      _=‖(Aₙ n z-A z)+A z‖ := congrArg norm he
      _≤‖Aₙ n z-A z‖+‖A z‖ := norm_add_le _ _
      _≤_ := by linarith [hClose n z (ball_subset_closedBall hz),hc z (ball_subset_closedBall hz)]
  have hF (n : ℕ) : MemLp (f n) 2 μ ∧
      (∫ z in S,‖f n z‖^2 ∂ν)≤(c+d n)^2*(∫ z in S,‖g n z-q z‖^2 ∂ν) :=
    native_hofer_CR_ball_bounded_operator_L2_square p γ (Aₙ n) (hAₙ n) (g n-q) (h.1 n) (c+d n) (hBd n)
  have hE (n : ℕ) : MemLp (e n) 2 μ ∧
      (∫ z in S,‖e n z‖^2 ∂ν)≤(d n)^2*(∫ z in S,‖q z‖^2 ∂ν) :=
    native_hofer_CR_ball_bounded_operator_L2_square p γ _ ((hAₙ n).sub hA) q hq (d n)
      (fun z hz=>hClose n z (ball_subset_closedBall hz))
  have hF' : NativeHoferCRLocalStrongL2 S f (0:P→W) := by
    refine ⟨fun n=>by simpa only [sub_zero] using (hF n).1,?_⟩
    have ht := ((tendsto_const_nhds (x:=c)).add hd).pow 2
    have ht' : Tendsto (fun n=>(c+d n)^2*(∫ z in S,‖g n z-q z‖^2 ∂ν)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.mul h.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
    simpa only [Pi.zero_apply,sub_zero] using (hF n).2
  have hE' : NativeHoferCRLocalStrongL2 S e (0:P→W) := by
    refine ⟨fun n=>by simpa only [sub_zero] using (hE n).1,?_⟩
    have ht := (hd.pow 2).mul_const (∫ z in S,‖q z‖^2 ∂ν)
    have ht' : Tendsto (fun n=>(d n)^2*(∫ z in S,‖q z‖^2 ∂ν)) atTop (𝓝 0) := by
      simpa only [zero_pow (show (2:ℕ)≠0 by decide),zero_mul] using ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _=>integral_nonneg (fun _=>sq_nonneg _)) (fun n=>?_ )
    simpa only [Pi.zero_apply,sub_zero] using (hE n).2
  have he (n : ℕ) : f n+e n=(fun z=>Aₙ n z (g n z))-(fun z=>A z (q z)) := by
    funext z
    change Aₙ n z (g n z-q z)+(Aₙ n z-A z) (q z)=Aₙ n z (g n z)-A z (q z)
    rw [map_sub,sub_apply]
    abel
  have hsum := native_hofer_CR_strong_L2_add S f e 0 0 hF' hE'
  refine ⟨fun n=>?_,?_⟩
  · simpa only [add_zero,sub_zero,he] using hsum.1 n
  · simpa only [add_zero,Pi.zero_apply,sub_zero,he,Pi.sub_apply] using hsum.2

theorem native_hofer_CR_uniform_right_factor_bilinear_strong_L2
    (p : P) (γ : ℝ) (A : P→D) (hA : ContinuousOn A (closedBall p γ))
    (r : P→W) (rₙ : ℕ→P→W) (hr : ContinuousOn r (closedBall p γ)) (hrₙ : ∀ n,ContinuousOn (rₙ n) (closedBall p γ))
    (d : ℕ→ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hClose : ∀ n,∀ z∈closedBall p γ,‖rₙ n z-r z‖≤d n)
    (g : ℕ→P→W) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p γ)))
    (h : NativeHoferCRLocalStrongL2 (ball p γ) g q) :
    NativeHoferCRLocalStrongL2 (ball p γ) (fun n z=>A z (g n z) (rₙ n z)) (fun z=>A z (q z) (r z)) := by
  let T := closedBall p γ
  let B := fun z=>(A z).flip
  have hB : ContinuousOn B T := (ContinuousLinearMap.flipₗᵢ ℝ W W W).continuous.comp_continuousOn hA
  obtain ⟨c,hc⟩ := (isCompact_closedBall p γ).exists_bound_of_continuousOn (f:=B) hB
  have hd' : Tendsto (fun n=>c*d n) atTop (𝓝 0) := by simpa only [mul_zero] using hd.const_mul c
  have hBnd (n : ℕ) (z : P) (hz : z∈T) : ‖B z (rₙ n z)-B z (r z)‖≤c*d n := by
    rw [←map_sub]
    exact ((B z).le_opNorm _).trans
      (mul_le_mul (hc z hz) (hClose n z hz) (norm_nonneg _) ((norm_nonneg _).trans (hc z hz)))
  exact native_hofer_CR_uniform_variable_multiplier_strong_L2 p γ (fun z=>B z (r z))
    (fun n z=>B z (rₙ n z)) (hB.clm_apply hr) (fun n=>hB.clm_apply (hrₙ n))
    (fun n=>c*d n) hd' hBnd g q hq h

#print axioms native_hofer_CR_ball_bounded_operator_L2_square
#print axioms native_hofer_CR_uniform_variable_multiplier_strong_L2
#print axioms native_hofer_CR_uniform_right_factor_bilinear_strong_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
