import CannasHarness.Chapter11HoferNativeBishopSameOriginalStrictLeftActualEnergy
import CannasHarness.Chapter11HoferNativeCompactAdaptedInverse

/-! Quantitative inverse only on the image of the actual derivative
of the observed characteristic filling, with injectivity at the
compact filling points. No inverse on the entire observation space
and no seam differentiability or regularity of a limit is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 820000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

omit [IsManifold IE ∞ M] in
theorem native_bishop_compact_actual_observed_filling_derivative_inverse_bound
    (ι : P→M) (j : M→V) (hj : ContMDiff IE IV ∞ j)
    {K Q : Set P} (hK : IsCompact K) (hQ : IsOpen Q) (hKQ : K⊆Q)
    (hι : ContMDiffOn IP IE ∞ ι Q)
    (hImm : ∀ p∈K,Injective (mfderiv IP IE ι p))
    (hObs : ∀ p∈K,Injective (mfderiv IE IV j (ι p))) :
    ∃ C>0,∀ p∈K,DifferentiableAt ℝ (j∘ι) p ∧
      fderiv ℝ (j∘ι) p=(mfderiv IE IV j (ι p)).comp (mfderiv IP IE ι p) ∧
      ∀ w : P,‖w‖≤C*‖fderiv ℝ (j∘ι) p w‖ := by
  have hs : ContDiffOn ℝ ∞ (j∘ι) Q := (hj.comp_contMDiffOn hι).contDiffOn
  have hLc : ContinuousOn (fderiv ℝ (j∘ι)) Q :=
    (hs.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen hQ (by rfl)
  have hEq (p : P) (hp : p∈K) : fderiv ℝ (j∘ι) p=
      (mfderiv IE IV j (ι p)).comp (mfderiv IP IE ι p) := by
    have hD := ((hι p (hKQ hp)).contMDiffAt (hQ.mem_nhds (hKQ hp))).mdifferentiableAt (by simp)
    rw [←mfderiv_eq_fderiv]
    exact mfderiv_comp p (hj.mdifferentiableAt (by simp)) hD
  have hi (p : P) (hp : p∈K) : Injective (fderiv ℝ (j∘ι) p) := by
    rw [hEq p hp]
    exact (hObs p hp).comp (hImm p hp)
  obtain ⟨c,hc,hLow⟩ := native_compact_continuous_injective_family_coercive hK
    (fderiv ℝ (j∘ι)) (hLc.mono hKQ) hi
  refine ⟨c⁻¹,inv_pos.mpr hc,fun p hp=>⟨((hs p (hKQ hp)).contDiffAt
    (hQ.mem_nhds (hKQ hp))).differentiableAt (by simp),hEq p hp,?_⟩⟩
  intro w
  rw [mul_comm c⁻¹,←div_eq_mul_inv]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hLow p hp w)

#print axioms native_bishop_compact_actual_observed_filling_derivative_inverse_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble

