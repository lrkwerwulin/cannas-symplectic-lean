import CannasHarness.Chapter30ActualCompactSupportDirectionalStokes
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Exact local top Stokes for the genuine exterior derivative of
an actual smooth compactly supported Euclidean differential form.
The alternating terms are literal directional derivatives of its
smooth compactly supported coefficients, not an assumed divergence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch30ActualVolumeStokes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On the true Haar chart, evaluate on any actual fixed frame. For a
top-degree form this is exactly the zero signed exterior integral
on an oriented Euclidean chart, before manifold support gluing. -/
theorem actual_compact_euclidean_exterior_integral_zero {n : ℕ}
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : E→E [⋀^Fin n]→L[ℝ]ℝ)
    (hα : ContDiff ℝ ∞ α) (hsup : HasCompactSupport α) (v : Fin (n+1)→E) :
    (∫ x,extDeriv α x v ∂μ)=0 := by
  let c (i : Fin (n+1)) (x : E) : ℝ := α x (i.removeNth v)
  have hci (i : Fin (n+1)) : ContDiff ℝ ∞ (c i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hα
  have hsi (i : Fin (n+1)) : HasCompactSupport (c i) :=
    hsup.comp_left (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).map_zero
  let A (i : Fin (n+1)) (x : E) : ℝ := ((-1:ℝ)^i.val) • (fderiv ℝ (c i) x) (v i)
  have hInt (i : Fin (n+1)) : Integrable (A i) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_const.smul (((hci i).continuous_fderiv (by simp)).clm_apply continuous_const)
    · exact HasCompactSupport.smul_left (f:=fun _ : E=>(-1:ℝ)^i.val) ((hsi i).fderiv_apply (𝕜:=ℝ) (v i))
  have hZero (i : Fin (n+1)) : (∫ x,A i x ∂μ)=0 := by
    change (∫ x,((-1:ℝ)^i.val) • (fderiv ℝ (c i) x) (v i) ∂μ)=0
    rw [integral_smul,actual_compact_support_directional_integral_zero μ (c i) (hci i) (hsi i) (v i),smul_zero]
  calc
    _ = ∫ x,∑ i,A i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [extDeriv_apply (hα.differentiable (by simp) x) v]
      simp [A,c,zsmul_eq_mul,smul_eq_mul]
    _ = ∑ i,∫ x,A i x ∂μ := integral_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _=>hInt i)
    _ = _ := by simp only [hZero,Finset.sum_const_zero]

#print axioms actual_compact_euclidean_exterior_integral_zero
end CannasHarness.Smooth.Ch30ActualVolumeStokes
