import CannasHarness.CodexAIGCUnnumbered15Wirtinger
import Mathlib.Analysis.Normed.Operator.Mul

/-! §15.3, printed p.87 / PDF95 b003: actual coordinate exterior
derivative of a finite sum of scalar coefficients times fixed wedge forms.
The existence and bidegrees of a coordinate graded basis are separate. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- Multiplying a fixed form by a varying complex scalar, as a real
continuous linear map in the scalar. -/
private def scalarTimesFixed (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    ℂ →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip ω

/-- Ordinary insertion wedge of one complex-valued covector with a
complex-valued k-form, both real multilinear in tangent arguments. -/
def covectorWedge (L : E →L[ℝ] ℂ) (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    E [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((scalarTimesFixed ω).comp L)

theorem covectorWedge_apply (L : E →L[ℝ] ℂ) (ω : E [⋀^Fin k]→L[ℝ] ℂ)
    (v : Fin (k + 1) → E) :
    covectorWedge L ω v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (L (v i) * ω (i.removeNth v)) := by
  change ContinuousAlternatingMap.alternatizeUncurryFin _ v = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem covectorWedge_add (L L' : E →L[ℝ] ℂ) (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    covectorWedge (L + L') ω = covectorWedge L ω + covectorWedge L' ω := by
  unfold covectorWedge
  rw [ContinuousLinearMap.comp_add, ContinuousAlternatingMap.alternatizeUncurryFin_add]

private theorem hasFDerivWithinAt_scalarTimesFixed
    {s : Set E} {x : E} {b : E → ℂ} {L : E →L[ℝ] ℂ}
    (hb : HasFDerivWithinAt b L s x) (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    HasFDerivWithinAt (fun y => b y • ω) ((scalarTimesFixed ω).comp L) s x :=
  (scalarTimesFixed ω).hasFDerivAt.comp_hasFDerivWithinAt x hb

/-- Single coefficient rule: `d(b • ω) = db ∧ ω` when ω is
fixed in coordinates. Includes the actual within-open derivative. -/
theorem extDerivWithin_scalarTimesFixed
    {s : Set E} {x : E} (hs : UniqueDiffWithinAt ℝ s x)
    {b : E → ℂ} (hb : DifferentiableWithinAt ℝ b s x) (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    extDerivWithin (fun y => b y • ω) s x =
      covectorWedge (fderivWithin ℝ b s x) ω := by
  rw [extDerivWithin, (hasFDerivWithinAt_scalarTimesFixed hb.hasFDerivWithinAt ω).fderivWithin hs]
  rfl

/-- First equality of block b003: differentiating a finite coordinate
expression with fixed k-forms gives the sum of coefficient differentials wedged
with their fixed forms. No basis/existence assumption is hidden in the sum. -/
theorem extDerivWithin_coefficientSum {ι : Type*} (I : Finset ι)
    {s : Set E} {x : E} (hs : UniqueDiffWithinAt ℝ s x)
    (b : ι → E → ℂ) (ω : ι → E [⋀^Fin k]→L[ℝ] ℂ)
    (hb : ∀ i ∈ I, DifferentiableWithinAt ℝ (b i) s x) :
    extDerivWithin (fun y => ∑ i ∈ I, b i y • ω i) s x =
      ∑ i ∈ I, covectorWedge (fderivWithin ℝ (b i) s x) (ω i) := by
  classical
  have h := HasFDerivWithinAt.sum (u := I)
    (fun i hi => hasFDerivWithinAt_scalarTimesFixed (hb i hi).hasFDerivWithinAt (ω i))
  have h' : HasFDerivWithinAt (fun y => ∑ i ∈ I, b i y • ω i)
      (∑ i ∈ I, (scalarTimesFixed (ω i)).comp (fderivWithin ℝ (b i) s x)) s x := by
    have heq : (∑ i ∈ I, fun y => b i y • ω i) = (fun y => ∑ i ∈ I, b i y • ω i) := by
      funext y
      exact Finset.sum_apply y I (fun i y => b i y • ω i)
    rw [← heq]
    exact h
  rw [extDerivWithin, h'.fderivWithin hs, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    map_sum]
  rfl

/-- On a complex coordinate model the genuine derivative of a coefficient
expansion is the sum of the two projected derivative-wedge sums.
No global bidegree or chart-gluing assertion is made. -/
theorem extDerivWithin_wirtingerCoefficientSum {ι : Type*} (I : Finset ι) {n : ℕ}
    {s : Set (Ch15Chart n)} {x : Ch15Chart n} (hs : UniqueDiffWithinAt ℝ s x)
    (b : ι → Ch15Chart n → ℂ)
    (ω : ι → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ)
    (hb : ∀ i ∈ I, DifferentiableWithinAt ℝ (b i) s x) :
    extDerivWithin (fun y => ∑ i ∈ I, b i y • ω i) s x =
      (∑ i ∈ I, covectorWedge
        (ch14CotangentTen Ch15Wirtinger.mulI (fderivWithin ℝ (b i) s x)) (ω i)) +
      ∑ i ∈ I, covectorWedge
        (ch14CotangentZeroOne Ch15Wirtinger.mulI (fderivWithin ℝ (b i) s x)) (ω i) := by
  rw [extDerivWithin_coefficientSum I hs b ω hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← covectorWedge_add, ch14Cotangent_split]


section Atlas

open scoped ContDiff Manifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]

/-- When a given form is already represented by a finite sum of coefficient
functions times fixed forms on the actual chart, b003 computes its actual
atlas exterior derivative at the chart's center. This does not produce the
basis expansion from b002 or assert a global Dolbeault decomposition. -/
theorem atlasExteriorDerivative_wirtingerCoefficientSum
    {ι : Type*} (I : Finset ι)
    (β : ComplexForm (Ch15Chart n) M k) (p : M)
    (b : ι → Ch15Chart n → ℂ)
    (shape : ι → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ)
    (hrep : EqOn (ComplexForm.inChart β p) (fun y => ∑ i ∈ I, b i y • shape i)
      (chartAt (Ch15Chart n) p).target)
    (hb : ∀ i ∈ I, DifferentiableWithinAt ℝ (b i) (chartAt (Ch15Chart n) p).target
      (chartAt (Ch15Chart n) p p)) :
    let C := Ch15Chart n
    let e := chartAt C p
    let D := fun i => fderivWithin ℝ (b i) e.target (e p)
    let η₁ := ∑ i ∈ I, covectorWedge (ch14CotangentTen Ch15Wirtinger.mulI (D i)) (shape i)
    let η₂ := ∑ i ∈ I, covectorWedge (ch14CotangentZeroOne Ch15Wirtinger.mulI (D i)) (shape i)
    (ComplexForm.exteriorDerivative β p) =
      (η₁ + η₂).compContinuousLinearMap (mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) e p) := by
  dsimp only
  let C := Ch15Chart n
  let e := chartAt C p
  have he : e p ∈ e.target := e.map_source (mem_chart_source C p)
  have hs : UniqueDiffWithinAt ℝ e.target (e p) :=
    e.open_target.uniqueDiffWithinAt he
  rw [ComplexForm.exteriorDerivative, extDerivWithin_congr' hrep he,
    extDerivWithin_wirtingerCoefficientSum I hs b shape hb]

end Atlas

#print axioms covectorWedge_apply
#print axioms covectorWedge_add
#print axioms extDerivWithin_scalarTimesFixed
#print axioms extDerivWithin_coefficientSum
#print axioms extDerivWithin_wirtingerCoefficientSum
#print axioms atlasExteriorDerivative_wirtingerCoefficientSum

end CannasHarness.Smooth.Ch15CoordinateExtDeriv

/-! Literal inverse coordinate change in §15.3, printed p. 86, PDF 94 b013. -/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth.Ch15Wirtinger

/-- The inverse change of basis on actual real continuous complex-valued covectors. -/
theorem cartesianCovectors_eq_wirtinger {n : ℕ} (j : Fin n) :
    dx j = (1 / 2 : ℂ) • (dz j + dzbar j) ∧
    dy j = (1 / (2 * Complex.I) : ℂ) • (dz j - dzbar j) := by
  constructor
  · ext v
    rw [dz_eq_dx_add_i_dy, dzbar_eq_dx_sub_i_dy]
    change dx j v = (1 / 2 : ℂ) * (dx j v + Complex.I * dy j v +
      (dx j v - Complex.I * dy j v))
    ring
  · ext v
    rw [dz_eq_dx_add_i_dy, dzbar_eq_dx_sub_i_dy]
    change dy j v = (1 / (2 * Complex.I) : ℂ) * (dx j v + Complex.I * dy j v -
      (dx j v - Complex.I * dy j v))
    have h : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp; ring

#print axioms cartesianCovectors_eq_wirtinger

end CannasHarness.Smooth.Ch15Wirtinger
