import CannasHarness.Chapter16ActualHW12LogPotentialContrast
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

/-! Original HW12 affine transition: the genuine complex chart
differential commutes with J, hence dᶜ pulls back. The derivative
of the pulled back covector has a Hessian term which cancels when
the original d dᶜ is antisymmetrized. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1650000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Ch16HW12Log
open Ch16ActualPotential Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "U" => hw12NonzeroFirst n
local notation "P" => hw12OriginalAffineTransition (n:=n)
local notation "J" => modelJ V
local notation "Cov" => V →L[ℝ] ℝ

theorem hw12OriginalTransition_maps_original_domain : MapsTo P U U := by
  intro x hx
  change P x 0 ≠ 0
  rw [hw12OriginalAffineTransition_first]
  exact inv_ne_zero hx

theorem hw12OriginalTransition_real_smooth : ContDiffOn ℝ ∞ P U :=
  hw12OriginalAffineTransition_smooth.restrict_scalars ℝ

theorem hw12OriginalTransition_actual_derivative_J (z u : V) (hz : z ∈ U) :
    fderiv ℝ P z (J u) = J (fderiv ℝ P z u) := by
  have h := ((hw12OriginalAffineTransition_smooth z hz).contDiffAt
    (hw12NonzeroFirst_open.mem_nhds hz)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  rw [h.fderiv_restrictScalars ℝ]
  change fderiv ℂ P z (Complex.I • u) = Complex.I • fderiv ℂ P z u
  exact map_smul _ _ _

def hw12OriginalPullRealOne (A : V → Cov) (z : V) : Cov :=
  (A (P z)).comp (fderiv ℝ P z)

theorem hw12OriginalPotentialDC_actual_pullback (f : V → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : V) (hz : z ∈ U) :
    potentialTrueDC (f ∘ P) z = hw12OriginalPullRealOne (potentialTrueDC f) z := by
  have hP := ((hw12OriginalTransition_real_smooth z hz).contDiffAt
    (hw12NonzeroFirst_open.mem_nhds hz)).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hF := hf.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) (P z)
  apply ContinuousLinearMap.ext
  intro v
  change potentialTrueDC (f ∘ P) z v = potentialTrueDC f (P z) (fderiv ℝ P z v)
  rw [potentialTrueDC_value, potentialTrueDC_value, fderiv_comp z hF hP,
    ContinuousLinearMap.comp_apply,hw12OriginalTransition_actual_derivative_J z v hz]

/-- Fréchet derivative of the actual pulled-back covector along the
given chart transition. Both actual derivatives of the chart occur. -/
theorem hw12OriginalPullRealOne_actual_derivative (A : V → Cov) (z u v : V)
    (hP : ContDiffAt ℝ 2 P z) (hA : DifferentiableAt ℝ A (P z)) :
    fderiv ℝ (hw12OriginalPullRealOne A) z u v =
      A (P z) (fderiv ℝ (fderiv ℝ P) z u v) +
        fderiv ℝ A (P z) (fderiv ℝ P z u) (fderiv ℝ P z v) := by
  have hP' : ContDiffAt ℝ 1 (fderiv ℝ P) z := hP.fderiv_right (by norm_num)
  have hD := (hP'.differentiableAt (by simp)).hasFDerivAt
  have hJ := hA.hasFDerivAt.comp z (hP.differentiableAt (by simp)).hasFDerivAt
  have hr := hJ.clm_comp hD
  exact congrArg (fun D : V →L[ℝ] Cov => D u v) hr.fderiv

theorem hw12OriginalPotentialTwo_real_pullback (f : V → ℝ) (hf : ContDiff ℝ ∞ f)
    (z u v : V) (hz : z ∈ U) :
    potentialTrueRealTwoForm (f ∘ P) z u v =
      potentialTrueRealTwoForm f (P z) (fderiv ℝ P z u) (fderiv ℝ P z v) := by
  let A := potentialTrueDC f
  have he : potentialTrueDC (f ∘ P) =ᶠ[𝓝 z] hw12OriginalPullRealOne A :=
    Filter.eventually_of_mem (hw12NonzeroFirst_open.mem_nhds hz)
      (fun x hx => hw12OriginalPotentialDC_actual_pullback f hf x hx)
  have hU : IsOpen (univ : Set V) := isOpen_univ
  have hAs : ContDiffOn ℝ ∞ A (univ : Set V) := potentialTrueDC_smooth hU hf.contDiffOn
  have hAt : ContDiffAt ℝ ∞ A (P z) :=
    (hAs (P z) (mem_univ (P z))).contDiffAt (hU.mem_nhds (mem_univ (P z)))
  have hA := hAt.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hle : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hP : ContDiffAt ℝ 2 P z :=
    ((hw12OriginalTransition_real_smooth z hz).contDiffAt (hw12NonzeroFirst_open.mem_nhds hz)).of_le hle
  have hSym := hP.isSymmSndFDerivAt (by simp)
  have hh := congrArg (A (P z)) (hSym.eq u v)
  rw [potentialTrueRealTwoForm_value,potentialTrueRealTwoForm_value,he.fderiv_eq,
    hw12OriginalPullRealOne_actual_derivative A z u v hP hA,
    hw12OriginalPullRealOne_actual_derivative A z v u hP hA]
  change (1/4 : ℝ) * ((A (P z) (fderiv ℝ (fderiv ℝ P) z u v) +
      fderiv ℝ A (P z) (fderiv ℝ P z u) (fderiv ℝ P z v)) -
    (A (P z) (fderiv ℝ (fderiv ℝ P) z v u) +
      fderiv ℝ A (P z) (fderiv ℝ P z v) (fderiv ℝ P z u))) =
    (1/4 : ℝ) *
      (fderiv ℝ A (P z) (fderiv ℝ P z u) (fderiv ℝ P z v) -
        fderiv ℝ A (P z) (fderiv ℝ P z v) (fderiv ℝ P z u))
  linarith only [hh]

#print axioms hw12OriginalTransition_maps_original_domain
#print axioms hw12OriginalTransition_real_smooth
#print axioms hw12OriginalTransition_actual_derivative_J
#print axioms hw12OriginalPotentialDC_actual_pullback
#print axioms hw12OriginalPullRealOne_actual_derivative
#print axioms hw12OriginalPotentialTwo_real_pullback

end CannasHarness.Ch16HW12Log
