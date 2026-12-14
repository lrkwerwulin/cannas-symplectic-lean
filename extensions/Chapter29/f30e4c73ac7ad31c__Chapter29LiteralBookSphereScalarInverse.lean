import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Filter Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereScalarInverse

/-- A continuous chosen scalar coordinate can be read out smoothly if its
image by an actual locally invertible scalar function is already smooth. -/
theorem contMDiffAt_scalar_readout {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {f : ℝ → ℝ} {g h : M → ℝ} {x : M} {D : ℝ}
    (hf : ContDiffAt ℝ ∞ f (g x)) (hD : HasDerivAt f D (g x)) (hd : D ≠ 0)
    (hg : ContinuousAt g x) (hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h x)
    (he : (fun y => f (g y)) =ᶠ[𝓝 x] h) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g x := by
  let e := hf.toOpenPartialHomeomorph f (hD.hasFDerivAt_equiv hd) (by simp)
  have hs : g x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source (hD.hasFDerivAt_equiv hd) (by simp)
  have hi : ContDiffAt ℝ ∞ e.symm (h x) := by
    have hx := he.eq_of_nhds
    change f (g x) = h x at hx
    rw [← hx]
    exact hf.to_localInverse (hD.hasFDerivAt_equiv hd) (by simp)
  have hw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (e.symm ∘ h) x :=
    hi.contMDiffAt.comp x hh
  apply hw.congr_of_eventuallyEq
  have hs' : ∀ᶠ y in 𝓝 x, g y ∈ e.source :=
    hg.eventually (e.open_source.mem_nhds hs)
  filter_upwards [hs',he] with y hy hyh
  change g y = e.symm (h y)
  change f (g y) = h y at hyh
  rw [← hyh]
  exact (e.left_inv hy).symm

/-- The literal positive square root, with its actual domain. The
inverse function theorem is applied to the square map, not supplied as
a regularity assumption on the original square root. -/
theorem literal_positive_sqrt_contDiffAt (x : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ Real.sqrt x := by
  let f := fun t : ℝ => t^2
  have hf : ContDiffAt ℝ ∞ f (Real.sqrt x) := (contDiff_id.pow 2).contDiffAt
  have hD : HasDerivAt f (2*Real.sqrt x) (Real.sqrt x) := by
    have h : HasDerivAt (fun t : ℝ => t^2)
        ((2 : ℝ) * (Real.sqrt x)^((2 : ℕ)-1) * 1) (Real.sqrt x) :=
      (hasDerivAt_id' (Real.sqrt x)).fun_pow 2
    have hh : (2 : ℝ) * (Real.sqrt x)^((2 : ℕ)-1) * 1 = 2*Real.sqrt x := by norm_num
    rw [hh] at h
    exact h
  have hDne : 2*Real.sqrt x ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hx).ne'
  have he : (fun y : ℝ => f (Real.sqrt y)) =ᶠ[𝓝 x] id := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact Real.sq_sqrt (le_of_lt hy)
  exact (contMDiffAt_scalar_readout hf hD hDne Real.continuous_sqrt.continuousAt
    contMDiffAt_id he).contDiffAt

def literalBandRadius (h : ℝ) : ℝ := Real.sqrt (1-h^2)
def literalBandNorthRadius (h : ℝ) : ℝ := literalBandRadius h / (1+h)

theorem literalBandRadius_pos (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    0 < literalBandRadius h := by
  exact Real.sqrt_pos.2 (by
    nlinarith [mul_pos (show 0 < 1 + h by linarith [hh.1])
      (show 0 < 1 - h by linarith [hh.2])])

theorem literalBandRadius_contDiffAt (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ literalBandRadius h := by
  have hp : 0 < 1-h^2 := by
    nlinarith [mul_pos (show 0 < 1 + h by linarith [hh.1])
      (show 0 < 1 - h by linarith [hh.2])]
  exact (literal_positive_sqrt_contDiffAt (1-h^2) hp).comp h
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt

theorem literalBandNorthRadius_contDiffAt (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ literalBandNorthRadius h :=
  (literalBandRadius_contDiffAt h hh).div (contDiff_const.add contDiff_id).contDiffAt
    (by linarith [hh.1])

#print axioms contMDiffAt_scalar_readout
#print axioms literal_positive_sqrt_contDiffAt
#print axioms literalBandRadius_pos
#print axioms literalBandRadius_contDiffAt
#print axioms literalBandNorthRadius_contDiffAt
end CannasHarness.Chapter29LiteralBookSphereScalarInverse

