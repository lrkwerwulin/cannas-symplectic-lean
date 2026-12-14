import CannasHarness.Chapter19ActualLegendreLocalIVP
import CannasHarness.Chapter19ActualLegendrePrintedCoordinates

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Matrix Module
open scoped ContDiff Topology BigOperators Matrix
open CannasHarness.Smooth.Ch19ActualLegendre

namespace CannasRawOriginalLegendre

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι]

private def dV (F : (E × E) → ℝ) (x v : E) := fderiv ℝ (fun y : E => F (x,y)) v
private def dX (F : (E × E) → ℝ) (x v : E) := fderiv ℝ (fun y : E => F (y,v)) x
private def dVV (F : (E × E) → ℝ) (x v : E) := fderiv ℝ (dV F x) v
private def dXV (F : (E × E) → ℝ) (x v : E) := fderiv ℝ (fun y : E => dV F y v) x

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private def printedH (b : Basis ι ℝ E) (F : (E × E) → ℝ) (x v : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => dVV F x v (b j) (b i)

private theorem rawNonsingular (b : Basis ι ℝ E) {F : (E × E) → ℝ} {U : Set E}
    (h : ∀ x ∈ U, ∀ v : E, (printedH b F x v).det ≠ 0) :
    Nonsingular F (U ×ˢ (univ : Set E)) := by
  intro z hz
  exact (covectorMatrix_det_ne_zero_iff b (velocityBlock F z)).mp (h _ hz.1 _)

/-- The exact closed-interval comparison with the printed double sum. -/
theorem literal_normal_form (b : Basis ι ℝ E)
    {F : (E × E) → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hdet : ∀ x ∈ U, ∀ v : E, (printedH b F x v).det ≠ 0)
    {a c : ℝ} (hac : a < c) {q : ℝ → E}
    (hq : ContDiffOn ℝ ∞ q (Icc a c)) (hm : MapsTo q (Icc a c) U) :
    let v := fun t => derivWithin q (Icc a c) t
    (∀ t ∈ Ioo a c, HasDerivWithinAt (fun s => dV F (q s) (v s))
        (dX F (q t) (v t)) (Icc a c) t) ↔
      ∀ t ∈ Ioo a c, ∀ j : ι, b.repr (derivWithin v (Icc a c) t) j =
        ∑ i : ι, (printedH b F (q t) (v t))⁻¹ j i *
          (dX F (q t) (v t) (b i) -
            ∑ k : ι, dXV F (q t) (v t) (b k) (b i) * b.repr (v t) k) := by
  dsimp only
  let v := fun t => derivWithin q (Icc a c) t
  have hnormal := actual_eulerLagrangeOn_iff_normalForm hU hF (rawNonsingular b hdet) hac hq hm
  have hc (t : ℝ) (ht : t ∈ Ioo a c) (j : ι) :=
    acceleration_original_coordinates b F (q t, v t)
      (hdet (q t) (hm (Ioo_subset_Icc_self ht)) (v t)) j
  constructor
  · intro hl t ht j
    exact (congrArg (fun p : E => b.repr p j) (hnormal.mp hl t ht)).trans (hc t ht j)
  · intro hl
    apply hnormal.mpr
    intro t ht
    apply b.repr.injective
    ext j
    exact (hl t ht j).trans (hc t ht j).symm

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private def literalSolution (U : Set E) (F : (E × E) → ℝ) (a : ℝ)
    (p w : E) (q : ℝ → E) : Prop :=
  q a = p ∧ deriv q a = w ∧
    ∃ r > (0 : ℝ),
      MapsTo q (Ioo (a-r) (a+r)) U ∧ ContDiffOn ℝ ∞ q (Ioo (a-r) (a+r)) ∧
      ∀ t ∈ Ioo (a-r) (a+r),
        HasDerivAt (fun s => dV F (q s) (deriv q s)) (dX F (q t) (deriv q t)) t

theorem literal_IVP_with_velocity_and_det (b : Basis ι ℝ E)
    {F : (E × E) → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set E)))
    (hdet : ∀ x ∈ U, ∀ v : E, (printedH b F x v).det ≠ 0)
    (a : ℝ) {p : E} (hp : p ∈ U) (w : E) :
    ∃ q : ℝ → E, literalSolution U F a p w q ∧
      ∀ y : ℝ → E, literalSolution U F a p w y → y =ᶠ[𝓝 a] q :=
  actual_legendre_local_eulerLagrange_ivp hU hF (rawNonsingular b hdet) a hp w

#print axioms literal_normal_form
#print axioms literal_IVP_with_velocity_and_det

end CannasRawOriginalLegendre
