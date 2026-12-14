import CannasHarness.Chapter16ActualHW12AmbientFSForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Closedness of the same literal normalized real Fubini–Study form.
The real Fréchet Hessian of its actual continuous alternating one-form
is symmetric, so the two genuine signed alternations vanish. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section

open Set ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.Ch16HW12Log

open Ch16ActualPotential

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "AltOne" => (V [⋀^Fin 1]→L[ℝ] ℝ)
local notation "AltTwo" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "AltThree" => (V [⋀^Fin 3]→L[ℝ] ℝ)

def hw12ActualChartDTwo (b : V → AltTwo) (z : V) : AltThree :=
  alternatizeUncurryFin (fderiv ℝ b z)

theorem hw12ActualPotentialOne_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hw12ActualPotentialOne f) :=
  (hw12CovectorToAltOne (n := n)).contDiff.comp
    (contDiffOn_univ.mp (potentialTrueDC_smooth isOpen_univ hf.contDiffOn))

private theorem hw12Two_le_smooth : (2 : ℕ∞ω) ≤ ∞ := by
  change ((2 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
  exact WithTop.coe_le_coe.mpr le_top

theorem hw12ActualPotentialAltTwo_fderiv {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (z : V) :
    fderiv ℝ (hw12ActualPotentialAltTwo f) z = (1/4 : ℝ) •
      ((alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).comp
        (fderiv ℝ (fderiv ℝ (hw12ActualPotentialOne f)) z)) := by
  let A : (V →L[ℝ] AltOne) →L[ℝ] AltTwo := alternatizeUncurryFinCLM (n := 1) ℝ V ℝ
  let L : (V →L[ℝ] AltOne) →L[ℝ] AltTwo := (1/4 : ℝ) • A
  have hOne : ContDiffAt ℝ ∞ (hw12ActualPotentialOne f) z :=
    (hw12ActualPotentialOne_smooth hf).contDiffAt
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (hw12ActualPotentialOne f)) z :=
    hOne.fderiv_right (by
      change (2 : ℕ∞ω) ≤ ∞
      exact hw12Two_le_smooth)
  have hc := L.hasFDerivAt.comp z (hD.differentiableAt (by simp)).hasFDerivAt
  have h : fderiv ℝ (hw12ActualPotentialAltTwo f) z =
      L.comp (fderiv ℝ (fderiv ℝ (hw12ActualPotentialOne f)) z) := hc.fderiv
  exact h.trans (ContinuousLinearMap.smul_comp (1/4 : ℝ) A _)

theorem hw12ActualPotentialAltTwo_chart_d_zero {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (z : V) :
    hw12ActualChartDTwo (hw12ActualPotentialAltTwo f) z = 0 := by
  have hOne : ContDiffAt ℝ ∞ (hw12ActualPotentialOne f) z :=
    (hw12ActualPotentialOne_smooth hf).contDiffAt
  have hSymm : ∀ u v : V, fderiv ℝ (fderiv ℝ (hw12ActualPotentialOne f)) z u v =
      fderiv ℝ (fderiv ℝ (hw12ActualPotentialOne f)) z v u :=
    hOne.isSymmSndFDerivAt (by simpa using hw12Two_le_smooth)
  unfold hw12ActualChartDTwo
  rw [hw12ActualPotentialAltTwo_fderiv hf z, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric hSymm, smul_zero]

theorem hw12ActualAmbientFS_chart_d_zero (z : V) :
    hw12ActualChartDTwo (hw12ActualAmbientFS (n := n)) z = 0 :=
  hw12ActualPotentialAltTwo_chart_d_zero hw12OriginalAffinePotential_smooth z

#print axioms hw12ActualChartDTwo
#print axioms hw12ActualPotentialOne_smooth
#print axioms hw12ActualPotentialAltTwo_fderiv
#print axioms hw12ActualPotentialAltTwo_chart_d_zero
#print axioms hw12ActualAmbientFS_chart_d_zero

end CannasHarness.Ch16HW12Log
