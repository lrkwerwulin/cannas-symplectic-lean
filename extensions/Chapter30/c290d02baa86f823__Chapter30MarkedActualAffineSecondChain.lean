import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Second chain rule for actual native derivatives on the local
affine models used for the regular moment levels. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Function Filter
open scoped ContDiff Topology

variable {U V F : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two derivatives of the actual function, not an independent quadratic
jet assigned to it. -/
def markedAffineSecondJet (f : U → V) (x : U) : U →L[ℝ] U →L[ℝ] V :=
  fderiv ℝ (fderiv ℝ f) x

theorem marked_affine_derivative_hasFDerivAt {f : U → V} {x : U}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fderiv ℝ f) (markedAffineSecondJet f x) x := by
  have hh : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (hh.differentiableAt (by norm_num)).hasFDerivAt

/-- The second chain rule on actual maps at the center. The first
derivatives are composed on a genuine neighborhood, then differentiated. -/
theorem marked_affine_second_chain {f : U → V} {g : V → F} {x : U}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (k l : U) :
    markedAffineSecondJet (g ∘ f) x k l =
      fderiv ℝ g (f x) (markedAffineSecondJet f x k l) +
      markedAffineSecondJet g (f x) (fderiv ℝ f x k) (fderiv ℝ f x l) := by
  have hF : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hA : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by norm_num)
  have hB : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (f y) :=
    hF.continuousAt.tendsto.eventually (hg.eventually (by norm_num))
  have hE : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] (fun y => (fderiv ℝ g (f y)).comp (fderiv ℝ f y)) := by
    filter_upwards [hA,hB] with y ha hb
    exact fderiv_comp y (hb.differentiableAt (by norm_num)) (ha.differentiableAt (by norm_num))
  have hC := (marked_affine_derivative_hasFDerivAt hg).comp x hF
  have h := (hC.clm_comp (marked_affine_derivative_hasFDerivAt hf)).congr_of_eventuallyEq hE
  exact congrArg (fun D : U →L[ℝ] U →L[ℝ] F => D k l) h.fderiv

/-- Two native derivatives of a genuine constant near the point vanish. -/
theorem marked_affine_second_of_constant_germ {f : U → V} {x : U} {v : V}
    (h : f =ᶠ[𝓝 x] fun _ => v) :
    markedAffineSecondJet f x = 0 := by
  have hE := h.fderiv (𝕜 := ℝ)
  have hh : fderiv ℝ f =ᶠ[𝓝 x] fun _ => (0 : U →L[ℝ] V) := by
    filter_upwards [hE] with y hy
    exact hy.trans (hasFDerivAt_const v y).fderiv
  exact ((hasFDerivAt_const (0 : U →L[ℝ] V) x).congr_of_eventuallyEq hh).fderiv

end Cannas.ActualCoisotropicAffine
