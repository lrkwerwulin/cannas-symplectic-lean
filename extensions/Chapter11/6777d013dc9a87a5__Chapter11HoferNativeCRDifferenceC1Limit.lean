import CannasHarness.Chapter11HoferNativeCRDifferenceAdjoint
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Genuine first Frechet derivatives arise as the two one-sided
difference quotients at the actual native points. A C¹ compact
support supplies a global first derivative bound and therefore a
single bound for all difference quotients without a second jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11900000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferCRPositiveStep (ε : ℝ) (n : ℕ) : ℝ :=
  (ε/2)*(1/((n:ℝ)+1))

theorem native_hofer_CR_positive_step_lt {ε : ℝ} (hε : 0<ε) (n : ℕ) :
    0<nativeHoferCRPositiveStep ε n ∧ nativeHoferCRPositiveStep ε n<ε := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have h := (div_le_iff₀ hn).mpr (show (1:ℝ)≤1*((n:ℝ)+1) by
    rw [one_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  change 0<(ε/2)*(1/((n:ℝ)+1)) ∧ (ε/2)*(1/((n:ℝ)+1))<ε
  refine ⟨mul_pos (half_pos hε) (div_pos zero_lt_one hn),?_⟩
  have hh := mul_le_mul_of_nonneg_left h (half_pos hε).le
  exact hh.trans_lt (by rw [mul_one]; exact half_lt_self hε)

theorem native_hofer_CR_positive_step_tendsto_zero (ε : ℝ) :
    Tendsto (nativeHoferCRPositiveStep ε) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ=>ε/2*(1/((n:ℝ)+1))) atTop (𝓝 (0:ℝ))
  simpa only [mul_zero] using (tendsto_const_nhds (x:=ε/2)).mul h

/-- No C² approximation is used: this is the actual slope criterion
for a Fréchet differentiable real-plane function on the true line. -/
theorem native_hofer_CR_difference_quotient_tendsto
    (u : P→ℝ) (e z : P) (hu : DifferentiableAt ℝ u z)
    (h : ℕ→ℝ) (hlim : Tendsto h atTop (𝓝 0)) (hne : ∀ n,h n≠0) :
    Tendsto (fun n=>nativeHoferCRDifferenceQuotient u e (h n) z) atTop
      (𝓝 (fderiv ℝ u z e)) := by
  let g : ℝ→ℝ := fun t=>u (z+t • e)
  have he : HasDerivAt (fun t : ℝ=>z+t • e) e 0 := by
    have hh := (hasDerivAt_const_add_iff z).mpr ((hasDerivAt_id (0:ℝ)).smul_const e)
    simpa only [id_eq,one_smul] using hh
  have hg : HasDerivAt g (fderiv ℝ u z e) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have hn : Tendsto h atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall (fun n=>hne n)⟩
  simpa only [Function.comp_def,zero_add,g,zero_smul,add_zero,smul_eq_mul,
    nativeHoferCRDifferenceQuotient,nativeHoferCRTranslatedDifference] using
      hg.tendsto_slope_zero.comp hn

theorem native_hofer_CR_C1_compact_fderiv_bound
    (u : P→ℝ) (hu : ContDiff ℝ 1 u) (hK : HasCompactSupport u) :
    ∃ M≥0,∀ z,‖fderiv ℝ u z‖≤M := by
  have hc : Continuous (fun z=>‖fderiv ℝ u z‖) := (hu.continuous_fderiv one_ne_zero).norm
  have hB := (show IsCompact (tsupport u) from hK).bddAbove_image hc.continuousOn
  rcases hB with ⟨b,hb⟩
  refine ⟨max b 0,le_max_right _ _,fun z=>?_⟩
  by_cases hz : z∈tsupport u
  · exact (hb (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  · rw [fderiv_of_notMem_tsupport ℝ hz,norm_zero]
    exact le_max_right _ _

/-- The exact difference quotient, even for large or negative
steps, obeys the Lipschitz bound deriving from the global operator
norm bound on the first derivative. -/
theorem native_hofer_CR_difference_quotient_le_of_fderiv
    (u : P→ℝ) (hu : Differentiable ℝ u) {M : ℝ} (hM : 0≤M)
    (hD : ∀ z,‖fderiv ℝ u z‖≤M) (e z : P) (h : ℝ) :
    ‖nativeHoferCRDifferenceQuotient u e h z‖≤M*‖e‖ := by
  by_cases h₀ : h=0
  · rw [h₀,nativeHoferCRDifferenceQuotient,inv_zero,zero_mul,norm_zero]
    exact mul_nonneg hM (norm_nonneg e)
  · have hB :
        ‖u (z+h • e)-u z‖≤M*‖(z+h • e)-z‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>hu x) (fun x _=>hD x)
        convex_univ (mem_univ z) (mem_univ (z+h • e))
    rw [show (z+h • e)-z=h • e by abel,norm_smul] at hB
    rw [nativeHoferCRDifferenceQuotient,nativeHoferCRTranslatedDifference,norm_mul,norm_inv]
    calc
      _ ≤ ‖h‖⁻¹*(M*(‖h‖*‖e‖)) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (norm_nonneg h))
      _ = M*‖e‖ := by field_simp [norm_ne_zero_iff.mpr h₀]

#print axioms native_hofer_CR_difference_quotient_tendsto
#print axioms native_hofer_CR_C1_compact_fderiv_bound
#print axioms native_hofer_CR_difference_quotient_le_of_fderiv
end CannasHarness.Smooth.Ch11HoferNativeBoundary
