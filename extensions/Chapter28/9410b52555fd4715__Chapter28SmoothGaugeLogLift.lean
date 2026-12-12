import CannasHarness.Chapter28LocalExponentialLog

/-! ACTUAL smooth local Lie-algebra lift of an actual smooth group-valued
function, normalized at its actual value at the selected base point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SmoothGaugeLogLift
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28LocalExponentialLog
variable {D G V : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- No logarithm, covering-space lift or local group chart is supplied.
The exponential is explicit in this generic helper; genuine Circle products
supply the already CONSTRUCTED calibrated exponential separately. -/
theorem exists_ball_smoothGaugeLogLift (e : CalibratedExponential D G)
    (h : V → G) {U : Set V} (hU : IsOpen U)
    (hh : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,D) ∞ h U) (x₀ : V) (hx₀ : x₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ U ∧ ∃ k : V → D,
      ContDiffOn ℝ ∞ k (ball x₀ r) ∧ k x₀ = 0 ∧
      ∀ x ∈ ball x₀ r, h x = e.exp (k x) * h x₀ := by
  obtain ⟨L⟩ := exists_localExponentialLog e
  let f : V → G := fun x ↦ h x * (h x₀)⁻¹
  have hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,D) ∞ f U := hh.mul contMDiffOn_const
  have hf₀ : f x₀ = 1 := mul_inv_cancel _
  let W := U ∩ f ⁻¹' L.chart.target
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU L.chart.open_target
  have hft : f x₀ ∈ L.chart.target := hf₀.symm ▸ L.one_mem
  have hxW : x₀ ∈ W := ⟨hx₀,hft⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hxW)
  let k : V → D := L.chart.symm ∘ f
  have hk : ContDiffOn ℝ ∞ k (ball x₀ r) :=
    (L.inverse_smooth.comp (hf.mono (fun _ hx ↦ (hsub hx).1)) (fun _ hx ↦ (hsub hx).2)).contDiffOn
  have hk₀ : k x₀ = 0 := by
    change L.chart.symm (f x₀) = 0
    rw [hf₀,L.log_one]
  refine ⟨r,hr,fun _ hx ↦ (hsub hx).1,k,hk,hk₀,?_⟩
  intro x hx
  have H : e.exp (k x) = h x * (h x₀)⁻¹ := L.exp_log (hsub hx).2
  rw [H,mul_assoc,inv_mul_cancel,mul_one]

end CannasHarness.Chapter28SmoothGaugeLogLift
