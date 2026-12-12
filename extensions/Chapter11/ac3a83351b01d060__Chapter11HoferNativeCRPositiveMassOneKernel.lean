import CannasHarness.Chapter11HoferNativeCRWholeL2Young

/-! Actual nonnegative smooth scalar kernels with unit mass for
the original product Lebesgue measure, inside each positive radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Choose a smooth cutoff with smaller open support and then divide by
its strictly positive actual mass; both mass and norm mass are exactly 1. -/
theorem native_hofer_CR_exists_smooth_nonnegative_mass_one_kernel
    (ρ : ℝ) (hρ : 0<ρ) :
    ∃ η : P→ℝ, ContDiff ℝ ∞ η ∧ (∀ x,0≤η x) ∧
      support η=ball (0:P) (ρ/2) ∧ tsupport η⊆ball (0:P) ρ ∧
      HasCompactSupport η ∧ 0<η 0 ∧
      Integrable η ν ∧ (∫ x,η x ∂ν)=1 ∧ (∫ x,‖η x‖ ∂ν)=1 := by
  have hh : 0<ρ/2 := by linarith
  have hSub : ({(0:P)} : Set P)⊆ball (0:P) (ρ/2) :=
    singleton_subset_iff.mpr (mem_ball_self hh)
  obtain ⟨χ,hχ,hRange,hSupport,hAt⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ,P)) (n:=(⊤:ℕ∞))
      isOpen_ball isClosed_singleton hSub
  have hC : ContDiff ℝ ∞ χ := hχ.contDiff
  have hχ₀ : ∀ z,0≤χ z := fun z=>(hRange (mem_range_self z)).1
  have hOne : χ 0=1 := (hAt 0).mp (mem_singleton _)
  have hS : tsupport χ⊆closedBall (0:P) (ρ/2) := by
    change closure (support χ)⊆_
    rw [hSupport]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have hCompact : HasCompactSupport χ :=
    (isCompact_closedBall (0:P) (ρ/2)).of_isClosed_subset (isClosed_tsupport χ) hS
  have hI : Integrable χ ν := hC.continuous.integrable_of_hasCompactSupport hCompact
  let m := ∫ z,χ z ∂ν
  have hm : 0<m := integral_pos_of_integrable_nonneg_nonzero hC.continuous hI hχ₀
    (show χ 0≠0 by rw [hOne]; exact one_ne_zero)
  let η : P→ℝ := fun z=>m⁻¹*χ z
  have hη : ContDiff ℝ ∞ η := contDiff_const.mul hC
  have hη₀ : ∀ z,0≤η z := fun z=>mul_nonneg (inv_pos.mpr hm).le (hχ₀ z)
  have hSupport' : support η=support χ := by
    ext z
    change m⁻¹*χ z≠0 ↔ χ z≠0
    rw [mul_ne_zero_iff]
    exact ⟨And.right,fun hz=>⟨(inv_pos.mpr hm).ne',hz⟩⟩
  have hT : tsupport η=tsupport χ := congrArg closure hSupport'
  have hEtaC : HasCompactSupport η := by
    change IsCompact (tsupport η)
    rw [hT]
    exact hCompact
  have hEtaOne : (∫ z,η z ∂ν)=1 := by
    change (∫ z,m⁻¹*χ z ∂ν)=1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  have hNormOne : (∫ z,‖η z‖ ∂ν)=1 := by
    simp_rw [Real.norm_of_nonneg (hη₀ _)]
    exact hEtaOne
  exact ⟨η,hη,hη₀,hSupport'.trans hSupport,hT.subset.trans
    (hS.trans (closedBall_subset_ball (by linarith))),hEtaC,
    by change 0<m⁻¹*χ 0; rw [hOne,mul_one]; exact inv_pos.mpr hm,
    hI.const_mul _,hEtaOne,hNormOne⟩

#print axioms native_hofer_CR_exists_smooth_nonnegative_mass_one_kernel
end CannasHarness.Smooth.Ch11HoferNativeBoundary
