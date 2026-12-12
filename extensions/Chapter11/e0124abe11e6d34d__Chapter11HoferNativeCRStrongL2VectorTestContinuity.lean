import CannasHarness.Chapter11HoferNativeCRMixedNormalTestC2

/-! A genuine compact scalar continuous test pairs continuously
with strong local L² vectors, in the true Bochner integral.
This permits first-derivative tests without any C² assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16900000
set_option synthInstance.maxHeartbeats 925000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_strong_L2_vector_test_integral_tendsto
    (p : P) (γ : ℝ) (ψ : P→ℝ) (hψ : Continuous ψ) (hS : tsupport ψ⊆ball p γ)
    (g : ℕ→P→W) (q : P→W) (hQ : MemLp q 2 (Measure.restrict ν (ball p γ)))
    (h : NativeHoferCRLocalStrongL2 (ball p γ) g q) :
    Tendsto (fun n=>∫ z in ball p γ,ψ z • g n z ∂ν) atTop
      (𝓝 (∫ z in ball p γ,ψ z • q z ∂ν)) := by
  let S := ball p γ
  let μ := Measure.restrict ν S
  let w := fun n=>g n-q
  let a := fun z=>‖ψ z‖
  letI : IsFiniteMeasureOnCompacts μ := by dsimp [μ]; infer_instance
  have hK : HasCompactSupport ψ := (isCompact_closedBall p γ).of_isClosed_subset
    (isClosed_tsupport _) (hS.trans ball_subset_closedBall)
  have ha : MemLp a 2 μ := (hψ.memLp_of_hasCompactSupport (μ:=μ) hK).norm
  let M := ‖ha.toLp a‖
  have iG (n : ℕ) : Integrable (fun z=>ψ z • g n z) μ :=
    native_hofer_CR_ball_test_smul_L2_field_integrable p γ ψ hψ hS (g n)
      (native_hofer_CR_local_L2_approx_memLp S g q h hQ n)
  have iQ : Integrable (fun z=>ψ z • q z) μ :=
    native_hofer_CR_ball_test_smul_L2_field_integrable p γ ψ hψ hS q hQ
  have hb (n : ℕ) : ‖(∫ z,ψ z • g n z ∂μ)-(∫ z,ψ z • q z ∂μ)‖≤
      M*Real.sqrt (∫ z,‖g n z-q z‖^2 ∂μ) := by
    let b := fun z=>‖w n z‖
    have hM : MemLp b 2 μ := (h.1 n).norm
    have hp := native_hofer_CR_real_L2_product_pairing_bound μ a b ha hM
    have hi : 0≤∫ z,a z*b z ∂μ := integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Real.norm_of_nonneg hi,native_hofer_real_Lp_two_norm_toLp μ b hM] at hp
    have he : (∫ z,ψ z • w n z ∂μ)=(∫ z,ψ z • g n z ∂μ)-(∫ z,ψ z • q z ∂μ) := by
      have he₀ : (fun z=>ψ z • w n z)=fun z=>ψ z • g n z-ψ z • q z := funext (fun z=>smul_sub (ψ z) (g n z) (q z))
      rw [he₀,integral_sub (iG n) iQ]
    rw [←he]
    calc
      _≤∫ z,‖ψ z • w n z‖ ∂μ := norm_integral_le_integral_norm _
      _=(∫ z,a z*b z ∂μ) := by simp only [a,b,norm_smul]
      _≤M*Real.sqrt (∫ z,‖g n z-q z‖^2 ∂μ) := hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hSq := (Real.continuous_sqrt.tendsto 0).comp h.2
  have hM : Tendsto (fun n=>M*Real.sqrt (∫ z in S,‖g n z-q z‖^2 ∂ν)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero,mul_zero] using
      (tendsto_const_nhds (x:=M)).mul hSq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hM (fun _=>dist_nonneg) (fun n=>?_ )
  rw [dist_eq_norm]
  exact hb n

#print axioms native_hofer_CR_strong_L2_vector_test_integral_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBoundary
