import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open Set

namespace CannasHarness.Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem all_smul_of_map_I_regularization (L : E →L[ℝ] ℂ)
    (h : ∀ v : E, L (Complex.I • v) = Complex.I * L v) (c : ℂ) (v : E) :
    L (c • v) = c * L v := by
  have hdecomp (z : ℂ) : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
  have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← hdecomp c]
    rw [add_smul, mul_smul]
    rfl
  rw [hsmul, map_add, map_smul, map_smul, h]
  change (c.re : ℂ) * L v + (c.im : ℂ) * (Complex.I * L v) = c * L v
  rw [← mul_assoc, ← add_mul, hdecomp]

private theorem chart_derivative_criterion_for_regularization {f : E → ℂ} {x : E} {L : E →L[ℝ] ℂ}
    (hreal : HasFDerivAt f L x) :
    DifferentiableAt ℂ f x ↔ ∀ v : E, L (Complex.I • v) = Complex.I * L v := by
  constructor
  · intro hc v
    have he := hreal.unique (hc.hasFDerivAt.restrictScalars ℝ)
    exact calc
      L (Complex.I • v) = (fderiv ℂ f x) (Complex.I • v) :=
        congrArg (fun A : E →L[ℝ] ℂ => A (Complex.I • v)) he
      _ = Complex.I * (fderiv ℂ f x) v := (fderiv ℂ f x).map_smul Complex.I v
      _ = Complex.I * L v :=
        congrArg (fun A : E →L[ℝ] ℂ => Complex.I * A v) he.symm
  · intro h
    let Lc : E →L[ℂ] ℂ :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := all_smul_of_map_I_regularization L h
        cont := L.continuous }
    have he : Lc.restrictScalars ℝ = L := by ext v; rfl
    exact (hasFDerivAt_of_restrictScalars ℝ hreal he).differentiableAt

/-- Differentiating Cauchy–Riemann in a constant direction and using symmetry
of the real Hessian gives Cauchy–Riemann for each evaluated real differential. -/
theorem realFDeriv_apply_preserves_CR
    {f : E → ℂ} {s : Set E} (hs : IsOpen s)
    (hr : ContDiffOn ℝ ∞ f s)
    (hCR : ∀ x ∈ s, ∀ w : E, fderiv ℝ f x (Complex.I • w) = Complex.I * fderiv ℝ f x w)
    (v : E) (x : E) (hx : x ∈ s) (w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x (Complex.I • w) =
      Complex.I * fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have hn := hs.mem_nhds hx
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hr.fderiv_of_isOpen (m := 1) hs (by
      change (2 : ℕ∞ω) ≤ ∞
      exact ENat.LEInfty.out)).contDiffAt hn).differentiableAt one_ne_zero
  let H := fderiv ℝ (fderiv ℝ f) x
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    (hr.contDiffAt hn).isSymmSndFDerivAt (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out : (2 : ℕ∞ω) ≤ ∞))
  have heval (z : E) :
      HasFDerivAt (fun y => fderiv ℝ f y z) ((ContinuousLinearMap.apply ℝ ℂ z).comp H) x :=
    (ContinuousLinearMap.apply ℝ ℂ z).hasFDerivAt.comp x hf'.hasFDerivAt
  have hevent (z : E) : (fun y => fderiv ℝ f y (Complex.I • z)) =ᶠ[𝓝 x]
      (fun y => Complex.I • fderiv ℝ f y z) := by
    filter_upwards [hn] with y hy
    exact hCR y hy z
  have h2 (z t : E) : H t (Complex.I • z) = Complex.I * H t z := by
    have hh : fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • z)) x =
        fderiv ℝ (fun y => Complex.I • fderiv ℝ f y z) x := (hevent z).fderiv_eq
    have hhh : fderiv ℝ (fun y => Complex.I • fderiv ℝ f y z) x =
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ z).comp H) :=
      ((heval z).const_smul Complex.I).fderiv
    exact congrArg (fun L : E →L[ℝ] ℂ => L t) ((heval _).fderiv.symm.trans (hh.trans hhh))
  have hw (u : E) : fderiv ℝ (fun y => fderiv ℝ f y v) x u = H u v :=
    congrArg (fun L : E →L[ℝ] ℂ => L u) (heval v).fderiv
  calc
    _ = H (Complex.I • w) v := hw _
    _ = H v (Complex.I • w) := hsymm _ _
    _ = Complex.I * H v w := h2 _ _
    _ = Complex.I * H w v := congrArg (fun a : ℂ => Complex.I * a) (hsymm _ _)
    _ = _ := congrArg (fun a : ℂ => Complex.I * a) (hw _).symm


variable [FiniteDimensional ℂ E]

/-- A real smooth scalar function on an open set in a finite-dimensional
complex model space is complex smooth if it satisfies Cauchy–Riemann.
The proof differentiates Cauchy–Riemann, and uses no analyticity theorem. -/
theorem contDiffOn_complex_of_real_CR {f : E → ℂ} {s : Set E} (hs : IsOpen s)
    (hr : ContDiffOn ℝ ∞ f s)
    (hCR : ∀ x ∈ s, ∀ w : E, fderiv ℝ f x (Complex.I • w) = Complex.I * fderiv ℝ f x w) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
      exact contDiffOn_zero.mpr hr.continuousOn
  | succ n ih =>
      have hcx (x : E) (hx : x ∈ s) : DifferentiableAt ℂ f x :=
        (chart_derivative_criterion_for_regularization
          ((hr.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).mpr
          (hCR x hx)
      have hcon : DifferentiableOn ℂ f s :=
        fun x hx => (hcx x hx).differentiableWithinAt
      have hd := contDiffOn_succ_of_fderiv_apply (n := (n : ℕ∞ω)) hcon (by simp)
      apply hd
      intro v
      have hrg : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y v) s :=
        (hr.fderiv_of_isOpen (m := ∞) hs (by simp)).continuousLinearMap_comp
          (ContinuousLinearMap.apply ℝ ℂ v)
      have hgc := ih hrg (realFDeriv_apply_preserves_CR hs hr hCR v)
      refine hgc.congr (fun x hx => ?_)
      rw [fderivWithin_of_isOpen hs hx]
      exact congrArg (fun L : E →L[ℝ] ℂ => L v) ((hcx x hx).fderiv_restrictScalars ℝ).symm

#print axioms realFDeriv_apply_preserves_CR
#print axioms contDiffOn_complex_of_real_CR
end CannasHarness.Smooth
