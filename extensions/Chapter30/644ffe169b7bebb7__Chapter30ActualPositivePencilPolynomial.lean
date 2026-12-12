import CannasHarness.Chapter30ActualPairedVolumeDeterminant
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! A connected nondegenerate affine pencil fixes the sign of
its actual signed normalized top coefficient. Thus the genuine
positive determinant density is a single degree-≤n polynomial
on the whole retained real interval, not merely a square-root
expression or a point-dependent family of sign choices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Module
open scoped Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Fix the orientation sign at the retained reference level
0, rather than taking an absolute value separately at t. -/
def bookPositivePairedAffinePolynomial (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) : ℝ[X] :=
  let q := bookNormalizedPairedAffinePolynomial B C v
  if 0≤q.eval 0 then q else -q

theorem book_positive_paired_affine_degree (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) : (bookPositivePairedAffinePolynomial B C v).natDegree≤n := by
  dsimp only [bookPositivePairedAffinePolynomial]
  split <;> simpa using book_normalized_paired_affine_degree B C v

theorem book_nondegenerate_affine_pencil_density_polynomial [FiniteDimensional ℝ V]
    (B C : LinearMap.BilinForm ℝ V) (b : Basis (PairIndex n) ℝ V)
    (hB : ∀ x y, B x y= -B y x) (hC : ∀ x y, C x y= -C y x)
    (I : Set ℝ) (hI : IsPreconnected I) (h0 : (0:ℝ)∈I)
    (hND : ∀ t∈I, ∀ x, (∀ y, (B-t•C) x y=0)→x=0) :
    ∀ t∈I,
      Real.sqrt (LinearMap.BilinForm.toMatrix b (B-t•C)).det =
        (bookPositivePairedAffinePolynomial B C b).eval t := by
  let q := bookNormalizedPairedAffinePolynomial B C b
  have hS (t : ℝ) : ∀ x y, (B-t•C) x y= -(B-t•C) y x := by
    intro x y
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hB x y,hC x y]
    ring
  have hDQ (t : ℝ) (ht : t∈I) :
      Real.sqrt (LinearMap.BilinForm.toMatrix b (B-t•C)).det=|q.eval t| ∧ q.eval t≠0 := by
    change _=|(bookNormalizedPairedAffinePolynomial B C b).eval t| ∧
      (bookNormalizedPairedAffinePolynomial B C b).eval t≠0
    rw [book_normalized_paired_affine_eval]
    exact book_normalized_paired_volume_sqrt_det (B-t•C) b (hS t) (hND t ht)
  have hNZ : (0:ℝ)∉q.eval '' I := by
    rintro ⟨t,ht,he⟩
    exact (hDQ t ht).2 he
  have hIm : OrdConnected (q.eval '' I) := (hI.image q.eval q.continuousOn).ordConnected
  intro t ht
  rw [(hDQ t ht).1]
  change |q.eval t|=(if 0≤q.eval 0 then q else -q).eval t
  have hm0 : q.eval 0∈q.eval '' I := mem_image_of_mem _ h0
  have hmt : q.eval t∈q.eval '' I := mem_image_of_mem _ ht
  by_cases hx : 0≤q.eval 0
  · rw [if_pos hx,abs_of_nonneg]
    by_contra! hh
    exact hNZ (hIm.out hmt hm0 ⟨hh.le,hx⟩)
  · rw [if_neg hx,Polynomial.eval_neg,abs_of_nonpos]
    by_contra! hh
    exact hNZ (hIm.out hm0 hmt ⟨(lt_of_not_ge hx).le,hh.le⟩)

#print axioms book_positive_paired_affine_degree
#print axioms book_nondegenerate_affine_pencil_density_polynomial
end CannasHarness.Smooth.Ch30BookCircle
