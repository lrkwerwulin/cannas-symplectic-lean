import CannasHarness.CodexAIGCChapter30NativeCircleAngleTangent
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The actual period-one angular parameter into the installed native
circle atlas. In addition to its literal integral factor, its true
derivative is invertible at every parameter, and its kernel is ℤ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Function Filter
open scoped Topology Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30NativeMoser

local notation "L" => NativeCircleLieModel
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IL" => 𝓘(ℝ,L)
local notation "κ" => (2 * Real.pi : ℝ)

def nativePeriodAngle (t : ℝ) : Circle := Circle.exp (κ*t)

theorem nativePeriodAngle_add (s t : ℝ) :
    nativePeriodAngle (s+t) = nativePeriodAngle s * nativePeriodAngle t := by
  simp only [nativePeriodAngle,mul_add,Circle.exp_add]

@[simp] theorem nativePeriodAngle_zero : nativePeriodAngle 0 = 1 := by
  simp [nativePeriodAngle]

theorem nativePeriodAngle_smooth : ContMDiff IR IL ∞ nativePeriodAngle :=
  (show ContMDiff IR IL ∞ Circle.exp from contMDiff_circleExp).comp
    ((contDiff_const.mul contDiff_id).contMDiff : ContMDiff IR IR ∞ (fun t : ℝ => κ*t))

theorem nativePeriodAngle_kernel (t : ℝ) : nativePeriodAngle t = 1 ↔
    ∃ j : ℤ, (j : ℝ) = t := by
  rw [nativePeriodAngle,Circle.exp_eq_one]
  have hk : κ ≠ 0 := by positivity
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(mul_left_cancel₀ hk (hj.trans (mul_comm _ _))).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j,mul_comm _ _⟩

theorem nativePeriodAngle_onto : Surjective nativePeriodAngle := by
  intro g
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  have hk : κ ≠ 0 := by positivity
  refine ⟨t/κ,?_⟩
  unfold nativePeriodAngle
  rw [← mul_div_assoc,mul_comm κ t,mul_div_cancel_right₀ _ hk]

/-- The genuine derivative into the installed manifold, not a chosen
angle-chart declaration. Nonzero is witnessed in the actual ℂ inclusion. -/
theorem nativePeriodAngle_derivative_bijective (s : ℝ) :
    Bijective (mfderiv IR IL nativePeriodAngle s : ℝ →L[ℝ] L) := by
  let D : ℝ →L[ℝ] L := mfderiv IR IL nativePeriodAngle s
  have hc := nativeCircleCoe_contMDiff.mdifferentiableAt (by simp)
    (x := nativePeriodAngle s)
  have hm := nativePeriodAngle_smooth.mdifferentiableAt (by simp) (x := s)
  have h := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) (mfderiv_comp s hc hm)
  rw [mfderiv_eq_fderiv] at h
  have hs : HasDerivAt (fun t : ℝ => κ*t) κ s := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul κ
  have hδ : HasDerivAt (fun t : ℝ => (nativePeriodAngle t : ℂ))
      (κ • (Complex.exp ((↑(κ*s) : ℂ) * Complex.I) * Complex.I)) s := by
    have he := (((Complex.ofRealCLM.hasDerivAt (x := κ*s)).mul_const Complex.I).cexp).scomp s hs
    simpa only [nativePeriodAngle,Function.comp_def,Circle.coe_exp,Complex.ofRealCLM_apply,
      Complex.ofReal_one,one_mul] using he
  let A : L →L[ℝ] ℂ := mfderiv IL 𝓘(ℝ,ℂ) (fun g : Circle => (g:ℂ)) (nativePeriodAngle s)
  let F : ℝ → ℂ := fun t : ℝ => (nativePeriodAngle t : ℂ)
  have hAD : fderiv ℝ F s 1 = A (D 1) := h
  have hz : D 1 ≠ 0 := by
    intro hD
    rw [hD,A.map_zero] at hAD
    have hh : fderiv ℝ F s 1 = _ := hδ.deriv
    exact (smul_ne_zero (by positivity : κ ≠ 0)
      (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)) (hh.symm.trans hAD)
  have hv (t : ℝ) : D t = t • D 1 := by
    calc
      D t = D (t • (1:ℝ)) := by simp
      _ = _ := map_smul D t 1
  change Bijective (D : ℝ → L)
  constructor
  · intro a b hE
    change D a = D b at hE
    have he : D (a-b) = 0 := by rw [map_sub,hE,sub_self]
    rw [hv] at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hz)
  · intro u
    have hn : D 1 (0 : Fin 1) ≠ 0 := by
      intro H
      apply hz
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi]
      exact H
    refine ⟨u 0 / D 1 0,?_⟩
    rw [hv]
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    change u 0 / D 1 0 * D 1 0 = u 0
    exact div_mul_cancel₀ _ hn

end CannasHarness.Smooth.Ch30NativeMoser

#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_kernel
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_onto
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativePeriodAngle_derivative_bijective
