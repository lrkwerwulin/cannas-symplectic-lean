import CannasHarness.CodexAIGCChapter30PrincipalIntegralClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Continuous period-one lifts of actual smooth circle functions are smooth.
The circle smoothness assumption is expressed in its ambient complex embedding. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]

private theorem complexArg_contDiffAt (z : ℂ) (hz : 0 < z.re) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have hd : ContDiffAt ℝ ∞ (fun w : ℂ => w.im / w.re) z :=
    Complex.imCLM.contDiff.contDiffAt.div Complex.reCLM.contDiff.contDiffAt hz.ne'
  have hc := Real.contDiff_arctan.contDiffAt.comp z hd
  apply hc.congr_of_eventuallyEq
  have hpos : ∀ᶠ w in 𝓝 z, 0 < w.re :=
    (Complex.reCLM.continuous.continuousAt).eventually (lt_mem_nhds hz)
  filter_upwards [hpos] with w hw
  change Complex.arg w = Real.arctan (w.im / w.re)
  rw [← Complex.tan_arg, Real.arctan_tan
    (Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw))
    (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw))]

/-- Smoothness of a given real lift, not just existence of a smooth branch.
At every point use the logarithm centered at the actual value of the lift. -/
theorem periodOneLog_contMDiffOn
    {U : Set B} (hU : IsOpen U) (u : B → Circle) (f : B → ℝ)
    (hu : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun y => (u y : ℂ)) U)
    (hf : ContinuousOn f U)
    (hl : ∀ y ∈ U, Circle.exp (2 * Real.pi * f y) = u y) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f U := by
  intro x hx
  let v : B → Circle := fun y => u y * (u x)⁻¹
  have hv : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun y => (v y : ℂ)) x := by
    have hmul : ContDiff ℝ ∞ (fun z : ℂ => z * (↑(u x) : ℂ)⁻¹) :=
      contDiff_id.mul contDiff_const
    simpa only [v, Circle.coe_mul, Circle.coe_inv, Function.comp_def] using
      hmul.contMDiff.contMDiffAt.comp x ((hu x hx).contMDiffAt (hU.mem_nhds hx))
  have hvx : 0 < (v x : ℂ).re := by simp [v]
  have ha := ((complexArg_contDiffAt (v x : ℂ) hvx).contMDiffAt).comp x hv
  let g : B → ℝ := fun y => f x + Complex.arg (v y : ℂ) / (2*Real.pi)
  have hadd : ContDiff ℝ ∞ (fun t : ℝ => f x + t / (2*Real.pi)) :=
    contDiff_const.add (contDiff_id.div_const _)
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g x := hadd.contMDiff.contMDiffAt.comp x ha
  have hnear : ∀ᶠ y in 𝓝 x, |f y - f x| < 1/2 := by
    have hfa := (hf x hx).continuousAt (hU.mem_nhds hx)
    exact (Metric.tendsto_nhds.mp hfa.tendsto (1/2) (by norm_num)).mono
      (fun y hy => by simpa only [Real.dist_eq] using hy)
  have heq : g =ᶠ[𝓝 x] f := by
    filter_upwards [hU.mem_nhds hx,hnear] with y hy hn
    have he : v y = Circle.exp (2*Real.pi*(f y-f x)) := by
      rw [mul_sub, Circle.exp_sub, hl y hy,hl x hx]
      rfl
    have hp : (0:ℝ) < Real.pi := Real.pi_pos
    have hlow : -Real.pi < 2*Real.pi*(f y-f x) := by
      have t := (abs_lt.mp hn).1
      nlinarith [mul_lt_mul_of_pos_left t hp]
    have hhigh : 2*Real.pi*(f y-f x) ≤ Real.pi := by
      have t := (abs_lt.mp hn).2
      nlinarith [mul_lt_mul_of_pos_left t hp]
    have hp' : (2:ℝ)*Real.pi ≠ 0 := by positivity
    change f x + Complex.arg (v y : ℂ) / (2*Real.pi) = f y
    rw [he, Circle.arg_exp hlow hhigh, mul_div_cancel_left₀ _ hp']
    ring
  exact (hg.congr_of_eventuallyEq heq.symm).contMDiffWithinAt

section Native
variable {D F P ι : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
  [ChartedSpace D Circle]
  {act : SmoothAction D Circle F P} {π : P → B}
  {C : ι → PrincipalChart (F := E) act π}

/-- Actual transition lifts are smooth if the circle coordinates in use
make its inclusion into the complex plane smooth. -/
theorem RealTransitionLifts.contMDiffOn_of_coe
    (f : RealTransitionLifts C)
    (hcoe : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)))
    (i j : ι) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f.coeff i j) ((C i).patch ∩ (C j).patch) :=
  periodOneLog_contMDiffOn ((C i).open_patch.inter (C j).open_patch)
    (transition (C i) (C j)) (f.coeff i j)
    (hcoe.comp_contMDiffOn (transition_contMDiffOn (C i) (C j))) (f.continuous i j)
    (fun y h => f.lift i j y h.1 h.2)

end Native
section StandardCircle

variable {F P ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : ι → PrincipalChart (F := E) act π}

/-- No extra ambient smoothness hypothesis for the canonical Mathlib
sphere atlas on the standard unit complex circle. -/
theorem RealTransitionLifts.contMDiffOn_standardCircle (f : RealTransitionLifts C)
    (i j : ι) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f.coeff i j) ((C i).patch ∩ (C j).patch) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact f.contMDiffOn_of_coe contMDiff_coe_sphere i j

end StandardCircle

#print axioms periodOneLog_contMDiffOn
#print axioms RealTransitionLifts.contMDiffOn_of_coe
#print axioms RealTransitionLifts.contMDiffOn_standardCircle
end CannasHarness.Smooth.Ch30Chern
