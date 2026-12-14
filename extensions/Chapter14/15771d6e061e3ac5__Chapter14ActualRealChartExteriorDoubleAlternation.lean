import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Basic

/-!
# Genuine second real derivative and double alternation

For the norm-valued real alternating chart field, the derivative of
its first exterior is the continuous alternatization map applied to the
actual second Fréchet derivative. The successive alternatizations
yield the literal signed differences of exchanged Hessian arguments.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Module ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

private theorem cx_alternation_two_le_smooth : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
  exact WithTop.coe_le_coe.mpr le_top

def cxActualContinuousChartD (u : E → E [⋀^Fin k]→L[ℝ] ℂ) (y : E) :
    E [⋀^Fin (k+1)]→L[ℝ] ℂ :=
  alternatizeUncurryFin (fderiv ℝ u y)

theorem cx_actual_continuous_chart_d_fderiv (u : E → E [⋀^Fin k]→L[ℝ] ℂ)
    {y : E} (hu : ContDiffAt ℝ ∞ u y) :
    fderiv ℝ (cxActualContinuousChartD u) y =
      (alternatizeUncurryFinCLM ℝ E ℂ).comp (fderiv ℝ (fderiv ℝ u) y) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ u) y := hu.fderiv_right (by
    change (2 : ℕ∞ω) ≤ ∞
    exact cx_alternation_two_le_smooth)
  have hd := hD.differentiableAt (by simp)
  exact ((alternatizeUncurryFinCLM ℝ E ℂ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv

theorem cx_actual_continuous_chart_d_twice_signed_pairs (u : E → E [⋀^Fin k]→L[ℝ] ℂ)
    {y : E} (hu : ContDiffAt ℝ ∞ u y) (v : Fin (k+2) → E) :
    let H := fderiv ℝ (fderiv ℝ u) y
    cxActualContinuousChartD (cxActualContinuousChartD u) y v =
      ∑ (i : Fin (k+1)), ∑ j ≥ i,
        (-1 : ℤ) ^ (i+j : ℕ) •
          (H (v i.castSucc) (v j.succ) (j.removeNth (i.castSucc.removeNth v)) -
            H (v j.succ) (v i.castSucc) (j.removeNth (i.castSucc.removeNth v))) := by
  change alternatizeUncurryFin (fderiv ℝ (cxActualContinuousChartD u) y) v = _
  rw [cx_actual_continuous_chart_d_fderiv u hu]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply _ v

theorem cx_actual_continuous_chart_d_twice_zero (u : E → E [⋀^Fin k]→L[ℝ] ℂ)
    {y : E} (hu : ContDiffAt ℝ ∞ u y) :
    cxActualContinuousChartD (cxActualContinuousChartD u) y = 0 := by
  change alternatizeUncurryFin (fderiv ℝ (cxActualContinuousChartD u) y) = 0
  rw [cx_actual_continuous_chart_d_fderiv u hu]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (hu.isSymmSndFDerivAt (by simpa using cx_alternation_two_le_smooth))

end

#print axioms cxActualContinuousChartD
#print axioms cx_actual_continuous_chart_d_fderiv
#print axioms cx_actual_continuous_chart_d_twice_signed_pairs
#print axioms cx_actual_continuous_chart_d_twice_zero

end CannasHarness.Chapter14ActualComplexification
