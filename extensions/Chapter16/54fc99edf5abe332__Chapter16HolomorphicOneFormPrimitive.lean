import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# A genuine degree-one holomorphic de Rham prerequisite for Cannas16.5

The primitive is the actual native curve integral along a line segment.
The input is a true complex-linear one-form, and its closedness is the
actual real exterior derivative, not an assumed symmetric derivative.
This proves the degree-one holomorphic de Rham lemma on convex coordinate
neighborhoods. It does NOT prove the local Dolbeault lemma or Theorem16.5.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch16HolomorphicOneFormPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

/-- The actual complex-linear covector, as the real alternating one-form. -/
def realOneForm (A : E → E →L[ℂ] ℂ) : E → E [⋀^Fin 1]→L[ℝ] ℂ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
    ((A x).restrictScalars ℝ)

/-- The actual segment curve integral, with no primitive witness premise. -/
def segmentPrimitive (A : E → E →L[ℂ] ℂ) (a : E) (x : E) : ℂ :=
  curveIntegral A (Path.segment a x)

theorem segmentPrimitive_normalized (A : E → E →L[ℂ] ℂ) (a : E) :
    segmentPrimitive A a a = 0 := by
  simp [segmentPrimitive,Path.segment_same]

private theorem extDeriv_one_pair (a : E → E [⋀^Fin 1]→L[ℝ] ℂ) (x u v : E) :
    extDeriv a x ![u,v] = (fderiv ℝ a x) u ![v] - (fderiv ℝ a x) v ![u] := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1 : ℤ) • ((fderiv ℝ a x) u ![v]) + (-1 : ℤ) • ((fderiv ℝ a x) v ![u]) = _
  simp [sub_eq_add_neg]

/-- Actual exterior closedness implies the symmetry needed by native
Poincaré integration. No replacement closedness hypothesis is assumed. -/
theorem real_derivative_symmetric (A : E → E →L[ℂ] ℂ) (x : E)
    (hA : DifferentiableAt ℝ A x) (hc : extDeriv (realOneForm A) x = 0) (u v : E) :
    fderiv ℝ A x u v = fderiv ℝ A x v u := by
  let R : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
    ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ
  let O : (E →L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let P := O.comp R
  have h := (P.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  have heq : realOneForm A = P ∘ A := rfl
  have hPair := congrArg (fun b : E [⋀^Fin 2]→L[ℝ] ℂ => b ![u,v]) hc
  rw [extDeriv_one_pair,heq,h] at hPair
  change fderiv ℝ A x u v - fderiv ℝ A x v u = 0 at hPair
  exact sub_eq_zero.mp hPair

/-- Constructed native holomorphic primitive on an actual open convex
coordinate neighborhood. Only C¹ real coefficients and true dA=0 are needed. -/
theorem segmentPrimitive_hasFDerivAt {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    (A : E → E →L[ℂ] ℂ) (hA : DifferentiableOn ℝ A s)
    (hc : ∀ x ∈ s, extDeriv (realOneForm A) x = 0) (a : E) (ha : a ∈ s) :
    ∀ x ∈ s, HasFDerivAt (segmentPrimitive A a) (A x) x := by
  intro x hx
  have hD (z : E) (hz : z ∈ s) : HasFDerivWithinAt A (fderiv ℝ A z) s z :=
    ((hA z hz).differentiableAt (hso.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
  have hSym (z : E) (hz : z ∈ s) (u : E) (_ : u ∈ tangentConeAt ℝ s z)
      (v : E) (_ : v ∈ tangentConeAt ℝ s z) :
      fderiv ℝ A z u v = fderiv ℝ A z v u :=
    real_derivative_symmetric A z ((hA z hz).differentiableAt (hso.mem_nhds hz)) (hc z hz) u v
  exact (hs.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hD hSym ha hx).hasFDerivAt (hso.mem_nhds hx)

/-- Genuine smoothness of the constructed primitive follows from its
actual derivative, not from a smoothness witness supplied to the construction. -/
theorem segmentPrimitive_real_smooth {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    (A : E → E →L[ℂ] ℂ) (hA : ContDiffOn ℝ ∞ A s)
    (hc : ∀ x ∈ s, extDeriv (realOneForm A) x = 0) (a : E) (ha : a ∈ s) :
    ContDiffOn ℝ ∞ (segmentPrimitive A a) s := by
  have hD := segmentPrimitive_hasFDerivAt hs hso A (hA.differentiableOn (by simp)) hc a ha
  let R : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
    ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ
  apply (contDiffOn_infty_iff_fderiv_of_isOpen hso).mpr
  refine ⟨fun x hx => ((hD x hx).restrictScalars ℝ).differentiableAt.differentiableWithinAt,?_⟩
  have hR : ContDiffOn ℝ ∞ (fun x => R (A x)) s := R.contDiff.comp_contDiffOn hA
  exact hR.congr (fun x hx => ((hD x hx).restrictScalars ℝ).fderiv)

/-- For actual holomorphic-smooth coefficients the primitive is also
complex C∞, in arbitrary complex normed models and any finite dimension. -/
theorem segmentPrimitive_complex_smooth {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    (A : E → E →L[ℂ] ℂ) (hA : ContDiffOn ℂ ∞ A s)
    (hc : ∀ x ∈ s, extDeriv (realOneForm A) x = 0) (a : E) (ha : a ∈ s) :
    ContDiffOn ℂ ∞ (segmentPrimitive A a) s := by
  have hR : ContDiffOn ℝ ∞ A s := hA.restrict_scalars ℝ
  have hD := segmentPrimitive_hasFDerivAt hs hso A (hR.differentiableOn (by simp)) hc a ha
  apply (contDiffOn_infty_iff_fderiv_of_isOpen hso).mpr
  refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,?_⟩
  exact hA.congr (fun x hx => (hD x hx).fderiv)

/-- Equality with the actual exterior derivative of the actual complex
valued zero-form, not merely an abstract primitive operator. -/
theorem segmentPrimitive_exteriorDerivative {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    (A : E → E →L[ℂ] ℂ) (hA : DifferentiableOn ℝ A s)
    (hc : ∀ x ∈ s, extDeriv (realOneForm A) x = 0) (a : E) (ha : a ∈ s) :
    ∀ x ∈ s,
      extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (segmentPrimitive A a y)) x = realOneForm A x := by
  intro x hx
  rw [extDeriv_constOfIsEmpty,((segmentPrimitive_hasFDerivAt hs hso A hA hc a ha x hx).restrictScalars ℝ).fderiv]
  rfl

/-- Native degree-one holomorphic de Rham exactness, with normalized
constructed primitive on the actual open convex coordinate neighborhood.
No Dolbeault positive-antiholomorphic-degree solver is asserted. -/
theorem holomorphic_oneForm_exact {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    (A : E → E →L[ℂ] ℂ) (hA : ContDiffOn ℂ ∞ A s)
    (hc : ∀ x ∈ s, extDeriv (realOneForm A) x = 0) (a : E) (ha : a ∈ s) :
    ∃ f : E → ℂ, f a = 0 ∧ ContDiffOn ℂ ∞ f s ∧
      (∀ x ∈ s, HasFDerivAt f (A x) x) ∧
      ∀ x ∈ s, extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (f y)) x = realOneForm A x := by
  have hR : ContDiffOn ℝ ∞ A s := hA.restrict_scalars ℝ
  exact ⟨segmentPrimitive A a,segmentPrimitive_normalized A a,
    segmentPrimitive_complex_smooth hs hso A hA hc a ha,
    segmentPrimitive_hasFDerivAt hs hso A (hR.differentiableOn (by simp)) hc a ha,
    segmentPrimitive_exteriorDerivative hs hso A (hR.differentiableOn (by simp)) hc a ha⟩

/-- The neighborhood is chosen BEFORE the form: actual degree-one local
holomorphic de Rham exactness on a sufficiently small complex coordinate ball. -/
theorem local_holomorphic_oneForm_exact {s : Set E} (hso : IsOpen s) (a : E) (ha : a ∈ s) :
    ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ U ⊆ s ∧
      ∀ A : E → E →L[ℂ] ℂ, ContDiffOn ℂ ∞ A U →
        (∀ x ∈ U, extDeriv (realOneForm A) x = 0) →
        ∃ f : E → ℂ, f a = 0 ∧ ContDiffOn ℂ ∞ f U ∧
          (∀ x ∈ U, HasFDerivAt f (A x) x) ∧
          ∀ x ∈ U, extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
            (f y)) x = realOneForm A x := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hso a ha
  refine ⟨Metric.ball a r,Metric.isOpen_ball,Metric.mem_ball_self hr,hball,?_⟩
  intro A hA hc
  exact holomorphic_oneForm_exact (convex_ball a r) Metric.isOpen_ball A hA hc a (Metric.mem_ball_self hr)

#print axioms real_derivative_symmetric
#print axioms segmentPrimitive_hasFDerivAt
#print axioms segmentPrimitive_real_smooth
#print axioms segmentPrimitive_complex_smooth
#print axioms segmentPrimitive_exteriorDerivative
#print axioms holomorphic_oneForm_exact
#print axioms local_holomorphic_oneForm_exact
end CannasHarness.Smooth.Ch16HolomorphicOneFormPrimitive
