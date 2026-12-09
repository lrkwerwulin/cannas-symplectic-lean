import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §5.2, printed pp. 31–32, with the author's errata: use the negative
chord length and negative perimeter. These are local formulas; no global
billiard return map or non-grazing continuation is assumed. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff BigOperators RealInnerProductSpace
namespace CannasHarness.Smooth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The generating function with the corrected negative sign. -/
def ch05NegativeChord (χ : ℝ → V) (x y : ℝ) : ℝ := -‖χ x - χ y‖

/-- The signed tangential component of the unit chord pointing from x to y. -/
def ch05ChordComponent (χ : ℝ → V) (x y : ℝ) (u : V) : ℝ :=
  ⟪χ y - χ x, u⟫ / ‖χ x - χ y‖

private theorem ch05Norm_negative_hasDerivAt {f : ℝ → V} {u : V} {x : ℝ}
    (hf : HasDerivAt f u x) (hn : f x ≠ 0) :
    HasDerivAt (fun t ↦ -‖f t‖) (-⟪f x, u⟫ / ‖f x‖) x := by
  have nz : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hh := HasDerivAt.neg (HasDerivAt.sqrt (HasDerivAt.norm_sq hf) (pow_ne_zero 2 nz))
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  convert hh using 1 <;> (first | rfl | (funext t; rfl) | (field_simp [nz] <;> ring))

/-- The true generating function is smooth away from chord collisions. -/
theorem ch05NegativeChord_smoothOn (χ : ℝ → V) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ch05NegativeChord χ p.1 p.2)
      {p : ℝ × ℝ | χ p.1 ≠ χ p.2} := by
  intro p hp
  have h : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ χ q.1 - χ q.2) :=
    (hχ.comp contDiff_fst).sub (hχ.comp contDiff_snd)
  exact (h.contDiffAt.norm ℝ (sub_ne_zero.mpr hp)).neg.contDiffWithinAt

/-- Corrected derivative in the first argument: the outgoing tangential
component, equal to cos θ under unit-speed parametrization. -/
theorem ch05NegativeChord_hasDerivAt_left (χ : ℝ → V) (x y : ℝ) (u : V)
    (hx : HasDerivAt χ u x) (hxy : χ x ≠ χ y) :
    HasDerivAt (fun t ↦ ch05NegativeChord χ t y) (ch05ChordComponent χ x y u) x := by
  have h := ch05Norm_negative_hasDerivAt (hx.sub_const (χ y)) (sub_ne_zero.mpr hxy)
  have hs : χ y - χ x = -(χ x - χ y) := (neg_sub ..).symm
  simpa only [ch05NegativeChord, ch05ChordComponent, hs, inner_neg_left] using h

/-- Corrected derivative in the second argument: the negative incoming
tangential component, conventionally denoted −w. -/
theorem ch05NegativeChord_hasDerivAt_right (χ : ℝ → V) (x y : ℝ) (u : V)
    (hy : HasDerivAt χ u y) (hxy : χ x ≠ χ y) :
    HasDerivAt (fun t ↦ ch05NegativeChord χ x t) (-ch05ChordComponent χ x y u) y := by
  have h := ch05Norm_negative_hasDerivAt (HasDerivAt.sub (hasDerivAt_const y (χ x)) hy) (sub_ne_zero.mpr hxy)
  have hs : χ y - χ x = -(χ x - χ y) := (neg_sub ..).symm
  simpa only [ch05NegativeChord, ch05ChordComponent, Pi.sub_apply, zero_sub,
    hs, inner_neg_right, inner_neg_left, neg_neg, neg_div] using h

/-- Finite cyclic action, allowing any specified cyclic successor. -/
def ch05NegativePerimeter {ι : Type*} [Fintype ι] (succ : Equiv.Perm ι)
    (χ : ℝ → V) (x : ι → ℝ) : ℝ :=
  ∑ i, ch05NegativeChord χ (x i) (x (succ i))

/-- The difference of outgoing and incoming tangential components at
a vertex. Its vanishing is the tangent matching part of reflection. -/
def ch05TangentMismatch {ι : Type*} (succ : Equiv.Perm ι)
    (χ : ℝ → V) (x : ι → ℝ) (u : ι → V) (i : ι) : ℝ :=
  ch05ChordComponent χ (x i) (x (succ i)) (u i) -
    ch05ChordComponent χ (x (succ.symm i)) (x i) (u i)

/-- First variation of the corrected finite action. The hypotheses
exclude collisions for every successive chord. -/
theorem ch05NegativePerimeter_hasDerivAt {ι : Type*} [Fintype ι]
    (succ : Equiv.Perm ι) (χ : ℝ → V) (x : ι → ℝ) (u : ι → V) (r : ι → ℝ)
    (hd : ∀ i, HasDerivAt χ (u i) (x i))
    (hn : ∀ i, χ (x i) ≠ χ (x (succ i))) :
    HasDerivAt (fun t : ℝ ↦ ch05NegativePerimeter succ χ (fun i ↦ x i + t * r i))
      (∑ i, ch05TangentMismatch succ χ x u i * r i) 0 := by
  have hc (i : ι) : HasDerivAt (fun t : ℝ ↦ χ (x i + t * r i)) (r i • u i) 0 := by
    have hd' : HasDerivAt χ (u i) ((fun t : ℝ ↦ x i + t * r i) 0) := by
      simpa using hd i
    have hpath : HasDerivAt (fun t : ℝ ↦ x i + t * r i) (r i) 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * r i) (r i) 0 := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (r i)
      exact hmul.const_add (x i)
    exact hd'.scomp 0 hpath
  have hi (i : ι) : HasDerivAt (fun t : ℝ ↦ ch05NegativeChord χ
      (x i + t * r i) (x (succ i) + t * r (succ i)))
      (ch05ChordComponent χ (x i) (x (succ i)) (u i) * r i -
        ch05ChordComponent χ (x i) (x (succ i)) (u (succ i)) * r (succ i)) 0 := by
    have hNZ : χ (x i + 0 * r i) - χ (x (succ i) + 0 * r (succ i)) ≠ 0 := by
      simpa using sub_ne_zero.mpr (hn i)
    have ht : HasDerivAt (fun t : ℝ ↦ χ (x i + t * r i) - χ (x (succ i) + t * r (succ i)))
        (r i • u i - r (succ i) • u (succ i)) 0 := (hc i).sub (hc (succ i))
    have h := ch05Norm_negative_hasDerivAt ht hNZ
    have hs : χ (x (succ i)) - χ (x i) = -(χ (x i) - χ (x (succ i))) := (neg_sub ..).symm
    have heq : ch05ChordComponent χ (x i) (x (succ i)) (u i) * r i -
        ch05ChordComponent χ (x i) (x (succ i)) (u (succ i)) * r (succ i) =
        -⟪χ (x i + 0 * r i) - χ (x (succ i) + 0 * r (succ i)),
          r i • u i - r (succ i) • u (succ i)⟫ /
        ‖χ (x i + 0 * r i) - χ (x (succ i) + 0 * r (succ i))‖ := by
      simp only [zero_mul, add_zero, ch05ChordComponent, hs, inner_neg_left,
        inner_sub_right, real_inner_smul_right]
      ring
    rw [heq]
    exact h
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)
  have he : (∑ i, (ch05ChordComponent χ (x i) (x (succ i)) (u i) * r i -
        ch05ChordComponent χ (x i) (x (succ i)) (u (succ i)) * r (succ i))) =
      ∑ i, ch05TangentMismatch succ χ x u i * r i := by
    simp only [ch05TangentMismatch, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have HH := Equiv.sum_comp succ (fun j ↦ ch05ChordComponent χ (x (succ.symm j)) (x j) (u j) * r j)
    simpa only [Equiv.symm_apply_apply] using HH
  rw [← he]
  exact h

/-- The noncolliding negative-perimeter stationary condition is exactly
matching incoming and outgoing tangential components at every vertex.
This does not select the reflected inward branch at grazing or prove a
global return map. -/
theorem ch05NegativePerimeter_stationary_iff_tangentMatching {ι : Type*} [Fintype ι]
    (succ : Equiv.Perm ι) (χ : ℝ → V) (x : ι → ℝ) (u : ι → V)
    (hd : ∀ i, HasDerivAt χ (u i) (x i))
    (hn : ∀ i, χ (x i) ≠ χ (x (succ i))) :
    (∀ r : ι → ℝ, HasDerivAt
      (fun t : ℝ ↦ ch05NegativePerimeter succ χ (fun i ↦ x i + t * r i)) 0 0) ↔
    ∀ i, ch05TangentMismatch succ χ x u i = 0 := by
  classical
  constructor
  · intro h i
    have hh := (ch05NegativePerimeter_hasDerivAt succ χ x u (Pi.single i 1) hd hn).unique (h _)
    rwa [Finset.sum_eq_single i, Pi.single_eq_same, mul_one] at hh
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · simp
  · intro h r
    simpa only [h, zero_mul, Finset.sum_const_zero] using ch05NegativePerimeter_hasDerivAt succ χ x u r hd hn

end CannasHarness.Smooth
#print axioms CannasHarness.Smooth.ch05NegativeChord_smoothOn
#print axioms CannasHarness.Smooth.ch05NegativeChord_hasDerivAt_left
#print axioms CannasHarness.Smooth.ch05NegativeChord_hasDerivAt_right

#print axioms CannasHarness.Smooth.ch05NegativePerimeter_stationary_iff_tangentMatching
