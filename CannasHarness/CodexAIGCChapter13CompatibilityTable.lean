import CannasHarness.CodexAIGCChapter13Triples
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The first two rows of the compatibility table
Cannas da Silva, physical PDF 83:b004, rows (omega,J) and (g,J).
The differential questions and the separate polar-decomposition row are not covered. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The positive inner product constructed from the compatible pair in
the first row, without a prior inner product as an input. -/
def ch13InnerProductOfPair (B : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V)
    (hs : ∀ u v, B u v = -B v u)
    (hJ : ∀ u, J (J u) = -u)
    (hInv : ∀ u v, B (J u) (J v) = B u v)
    (hPos : ∀ u, u ≠ 0 → 0 < B u (J u)) : PositiveInnerProduct V where
  bilinear := J.dualMap.comp B
  symmetric := by
    intro u v
    change B u (J v) = B v (J u)
    calc
      B u (J v) = -B (J v) u := hs u (J v)
      _ = B (J v) (-u) := (map_neg (B (J v)) u).symm
      _ = B (J v) (J (J u)) := congrArg (B (J v)) (hJ u).symm
      _ = B v (J u) := hInv v (J u)
  positive := hPos

@[simp] theorem ch13InnerProductOfPair_apply (B : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V)
    (hs : ∀ u v, B u v = -B v u)
    (hJ : ∀ u, J (J u) = -u)
    (hInv : ∀ u v, B (J u) (J v) = B u v)
    (hPos : ∀ u, u ≠ 0 → 0 < B u (J u)) (u v : V) :
    (ch13InnerProductOfPair B J hs hJ hInv hPos).bilinear u v = B u (J v) := rfl

/-- The bilinear form produced by the second row from a metric and J,
without assuming any prior symplectic form. -/
def ch13BilinearOfMetricComplex (g : PositiveInnerProduct V) (J : V →ₗ[ℝ] V) :
    LinearMap.BilinForm ℝ V := LinearMap.comp g.bilinear J

@[simp] theorem ch13BilinearOfMetricComplex_apply (g : PositiveInnerProduct V)
    (J : V →ₗ[ℝ] V) (u v : V) :
    ch13BilinearOfMetricComplex g J u v = g.bilinear (J u) v := rfl

/-- Orthogonality of J implies that the constructed form is skew and
nondegenerate, and recovers the initial metric in the printed sign. -/
theorem ch13BilinearOfMetricComplex_properties (g : PositiveInnerProduct V) (J : V →ₗ[ℝ] V)
    (hJ : ∀ u, J (J u) = -u)
    (hO : ∀ u v, g.bilinear (J u) (J v) = g.bilinear u v) :
    let B := ch13BilinearOfMetricComplex g J
    (∀ u v, B u v = -B v u) ∧
    (∀ u, (∀ v, B u v = 0) → u = 0) ∧
    ∀ u v, B u (J v) = g.bilinear u v := by
  refine ⟨?_,?_,hO⟩
  · intro u v
    change g.bilinear (J u) v = -g.bilinear (J v) u
    calc
      g.bilinear (J u) v = g.bilinear (J (J u)) (J v) := (hO (J u) v).symm
      _ = g.bilinear (-u) (J v) := congrArg (fun x ↦ g.bilinear x (J v)) (hJ u)
      _ = -g.bilinear u (J v) := congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L (J v)) (map_neg g.bilinear u)
      _ = -g.bilinear (J v) u := congrArg Neg.neg (g.symmetric u (J v))
  · intro u hu
    by_contra hn
    have h0 : g.bilinear (J u) (J u) = 0 := hu (J u)
    exact (g.positive u hn).ne' ((hO u u).symm.trans h0)

#print axioms ch13InnerProductOfPair
#print axioms ch13InnerProductOfPair_apply
#print axioms ch13BilinearOfMetricComplex
#print axioms ch13BilinearOfMetricComplex_apply
#print axioms ch13BilinearOfMetricComplex_properties
end CannasHarness.Smooth
