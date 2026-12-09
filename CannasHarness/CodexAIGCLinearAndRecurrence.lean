import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.OpenPos
import CannasHarness.Expansion3000.Reduction

/-!
# Recurrence and linear symplectic statements

Book numbering refers to the author's January 2006 edition.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology
open Filter Function MeasureTheory Set

namespace CannasHarness.Book

/-- Theorem 5.3 (Poincaré recurrence).
A finite measure positive on nonempty open sets abstracts the area form in the
source. The stronger measure-theoretic result needs only a measure-preserving map. -/
theorem poincare_return {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (φ : A → A) (hφ : MeasurePreserving φ μ μ)
    {p : A} {U : Set A} (hU : U ∈ 𝓝 p) :
    ∃ q ∈ U, ∃ n : ℕ, 0 < n ∧ φ^[n] q ∈ U := by
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  obtain ⟨q, hq, n, hn, hreturn⟩ :=
    hφ.conservative.exists_mem_iterate_mem' hV.measurableSet (hV.measure_ne_zero μ ⟨p, hpV⟩)
  exact ⟨q, hVU hq, n, Nat.pos_of_ne_zero hn, hVU hreturn⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Definition 12.1: a real-linear endomorphism that squares to minus the identity. -/
def IsLinearComplexStructure (J : V →ₗ[ℝ] V) : Prop :=
  ∀ u : V, J (J u) = -u

/-- Definition 12.2: the induced real bilinear form is a positive inner product. -/
def IsCompatibleComplexStructure (Ω : LinearMap.BilinForm ℝ V) (J : V →ₗ[ℝ] V) : Prop :=
  IsLinearComplexStructure J ∧
    (∀ u v : V, Ω u (J v) = Ω v (J u)) ∧
    ∀ u : V, u ≠ 0 → 0 < Ω u (J u)

/-- Proposition 12.3: existence of a compatible complex structure on a symplectic vector space. -/
def compatibleComplexStructureExistsStatement [FiniteDimensional ℝ V]
    (Ω : LinearMap.BilinForm ℝ V) : Prop :=
  Ω.IsAlt → Ω.Nondegenerate → ∃ J : V →ₗ[ℝ] V, IsCompatibleComplexStructure Ω J

-- Lemma 23.3 is the existing proof about the actual quotient I^ω / I.
#check CannasHarness.Linear.exists_canonical_reduction_form

end CannasHarness.Book
