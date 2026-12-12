import CannasHarness.Chapter05ArclengthChartCompatibility
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch05GeneratedAreaCalculus

/-- The native coordinate area pairing ds wedge dalpha. -/
def planeArea (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - w.1 * v.2

/-- Native exact differential calculation: an ACTUAL primitive of
alpha ds - W dY forces preservation of ds wedge dalpha. The second
variation symmetry is proved by real native Schwarz, never assumed. -/
theorem area_of_actual_primitive (A Y W : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x) (hW : ContDiffAt ℝ ∞ W x)
    (hprim : ∀ᶠ y in 𝓝 x, ∀ v : ℝ × ℝ,
      fderiv ℝ A y v = y.2 * v.1 - W y * fderiv ℝ Y y v) :
    ∀ v w : ℝ × ℝ,
      fderiv ℝ Y x v * fderiv ℝ W x w - fderiv ℝ Y x w * fderiv ℝ W x v = planeArea v w := by
  have hinf : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hdA : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) (by convert hinf using 1; norm_num)).differentiableAt (by norm_num)
  have hdY : DifferentiableAt ℝ (fderiv ℝ Y) x :=
    (hY.fderiv_right (m := 1) (by convert hinf using 1; norm_num)).differentiableAt (by norm_num)
  have hdW := (hW.differentiableAt (by simp)).hasFDerivAt
  have heval (v w : ℝ × ℝ) :
      fderiv ℝ (fderiv ℝ A) x w v =
        w.2 * v.1 - (W x * fderiv ℝ (fderiv ℝ Y) x w v + fderiv ℝ Y x v * fderiv ℝ W x w) := by
    have heq : (fun y => fderiv ℝ A y v) =ᶠ[𝓝 x]
        (fun y => y.2 * v.1 - W y * fderiv ℝ Y y v) := hprim.mono (fun y hy => hy v)
    have ha := hdA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hy := hdY.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have hr := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).mul_const v.1).sub (hdW.mul hy)
    have h := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w)
      ((ha.congr_of_eventuallyEq heq.symm).unique hr)
    simpa [mul_comm] using h
  have hsA := hA.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hinf)
  have hsY := hY.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using hinf)
  intro v w
  have h₁ := heval v w
  have h₂ := heval w v
  have h₃ := hsA.eq w v
  have h₄ := hsY.eq w v
  rw [h₃, h₄] at h₁
  unfold planeArea
  nlinarith [h₁, h₂]

/-- Same exact result expressed using the actual full differential of
(Y,W), rather than separate scalar derivatives. -/
theorem planeArea_pullback_of_actual_primitive (A Y W : ℝ × ℝ → ℝ) (x : ℝ × ℝ)
    (hA : ContDiffAt ℝ ∞ A x) (hY : ContDiffAt ℝ ∞ Y x) (hW : ContDiffAt ℝ ∞ W x)
    (hprim : ∀ᶠ y in 𝓝 x, ∀ v : ℝ × ℝ,
      fderiv ℝ A y v = y.2 * v.1 - W y * fderiv ℝ Y y v) :
    ∀ v w : ℝ × ℝ,
      planeArea (fderiv ℝ (fun y => (Y y, W y)) x v) (fderiv ℝ (fun y => (Y y, W y)) x w) = planeArea v w := by
  have hd := (hY.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hW.differentiableAt (by simp)).hasFDerivAt
  intro v w
  rw [hd.fderiv]
  exact area_of_actual_primitive A Y W x hA hY hW hprim v w

#print axioms area_of_actual_primitive
#print axioms planeArea_pullback_of_actual_primitive
end CannasHarness.Smooth.Ch05GeneratedAreaCalculus
