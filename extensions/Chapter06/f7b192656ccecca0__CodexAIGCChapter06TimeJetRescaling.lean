import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# An exact derivative bound for parameter-dependent Borel extension

For an endpoint time jet, only the real time axis is rescaled; the
spatial variables and every mixed Fréchet derivative are retained.
This is the small-scale estimate used to control the lower
derivatives of each true smooth endpoint-series summand. This
module does not claim smooth extension or realization of prescribed
jets by the whole series.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff BigOperators

namespace CannasHarness.Smooth.Ch06TimeJetRescaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time dilation leaves the genuine Banach spatial input unchanged. -/
def dilateTime (μ : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (μ • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ E)

theorem dilateTime_norm_le {μ : ℝ} (hμ : 1 ≤ μ) : ‖dilateTime (E := E) μ‖ ≤ μ := by
  have h0 : 0 ≤ μ := zero_le_one.trans hμ
  apply ContinuousLinearMap.opNorm_le_bound _ h0
  intro z
  change ‖(μ * z.1,z.2)‖ ≤ μ * ‖z‖
  rw [Prod.norm_def,max_le_iff,norm_mul,Real.norm_eq_abs,abs_of_nonneg h0]
  exact ⟨mul_le_mul_of_nonneg_left (norm_fst_le z) h0,
    (norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hμ)⟩

/-- At high time order n, dilute the amplitude by μ⁻ⁿ at the same
time as magnifying the real coordinate by μ. -/
def scaledTimeTerm (n : ℕ) (μ : ℝ) (f : ℝ × E → F) (z : ℝ × E) : F :=
  (μ ^ n)⁻¹ • f (dilateTime μ z)

/-- Any derivative order below the jet order gains at least one
inverse factor of the time dilation. This is a uniform bound on
the full derivative norm, not only on pure time directions. -/
theorem scaledTimeTerm_lower_derivative_bound {n k : ℕ} (hkn : k < n)
    {μ C : ℝ} (hμ : 1 ≤ μ) (hC : 0 ≤ C)
    (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f)
    (hF : ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ k (scaledTimeTerm n μ f) z‖ ≤ C / μ := by
  let D := dilateTime (E := E) μ
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hG : ContDiffAt ℝ k (f ∘ D) z :=
    ((hf.comp D.contDiff).of_le hk).contDiffAt
  change ‖iteratedFDeriv ℝ k (fun q ↦ (μ ^ n)⁻¹ • (f ∘ D) q) z‖ ≤ C / μ
  rw [iteratedFDeriv_const_smul_apply' hG,D.iteratedFDeriv_comp_right hf z hk,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hμ0.le n))]
  have hM : ‖(iteratedFDeriv ℝ k f (D z)).compContinuousLinearMap (fun _ ↦ D)‖ ≤ C * μ ^ k := by
    have hN : ‖(iteratedFDeriv ℝ k f (D z)).compContinuousLinearMap (fun _ ↦ D)‖ ≤
        ‖iteratedFDeriv ℝ k f (D z)‖ * ‖D‖ ^ k := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ k f (D z)).norm_compContinuousLinearMap_le (fun _ ↦ D)
    exact hN.trans (mul_le_mul (hF (D z))
      (pow_le_pow_left₀ (norm_nonneg D) (dilateTime_norm_le (E := E) hμ) k)
      (pow_nonneg (norm_nonneg D) k) hC)
  have hPow : μ ^ k * μ ≤ μ ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hμ (Nat.succ_le_of_lt hkn)
  calc
    _ ≤ (μ ^ n)⁻¹ * (C * μ ^ k) :=
      mul_le_mul_of_nonneg_left hM (inv_nonneg.mpr (pow_nonneg hμ0.le n))
    _ ≤ C / μ := by
      apply (le_div_iff₀ hμ0).mpr
      calc
        (μ ^ n)⁻¹ * (C * μ ^ k) * μ = C * ((μ ^ k * μ) / μ ^ n) := by
          rw [div_eq_mul_inv]
          ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left ((div_le_one₀ (pow_pos hμ0 n)).mpr hPow) hC
        _ = C := mul_one _

end CannasHarness.Smooth.Ch06TimeJetRescaling
