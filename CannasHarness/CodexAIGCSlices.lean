import CannasHarness.CodexAIGCReduction

/-!
# Slices of free actions

Cannas da Silva, §23.2. A slice is parametrized by an open Euclidean
ball, and its action map is the equivariant product chart. The quotient
in the slice corollary carries the actual quotient topology.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Definition 23.2, for the orbit projection from the zero level.
This characterizes the symplectic form on the reduced space of Theorem 23.1. -/
def IsReducedSymplecticForm {EZ Z EQ Q : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace Z] [ChartedSpace EZ Z]
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
    [TopologicalSpace Q] [ChartedSpace EQ Q] [IsManifold 𝓘(ℝ, EQ) ∞ Q]
    (i : Z → M) (π : Z → Q) (w : SymplecticForm E M) (wred : SymplecticForm EQ Q) : Prop :=
  Form.pullback (E := EZ) i w.form = Form.pullback (E := EZ) π wred.form

/-- An equivariant product chart of an invariant neighborhood at a free orbit. -/
structure SliceChart (ψ : SmoothAction D G E M) (p : M) (k : ℕ) (ε : ℝ) where
  chart : OpenPartialHomeomorph (G × EuclideanSpace ℝ (Fin k)) M
  source_eq : chart.source = univ ×ˢ Metric.ball 0 ε
  centered : chart (1, 0) = p
  smooth : ContMDiffOn (𝓘(ℝ, D).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
    𝓘(ℝ, E) ∞ chart chart.source
  smooth_inverse : ContMDiffOn 𝓘(ℝ, E)
    (𝓘(ℝ, D).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞ chart.symm chart.target
  action_formula : ∀ (g : G) (u : EuclideanSpace ℝ (Fin k)), u ∈ Metric.ball 0 ε →
    chart (g, u) = ψ.action g (chart (1, u))

/-- Theorem 23.5 in product-chart form, with Sε parametrized by a ball. -/
def freeSliceStatement [CompactSpace G] [T2Space G] [T2Space M]
    (ψ : SmoothAction D G E M) : Prop :=
  ∀ p : M, ψ.stabilizer p = ⊥ →
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ k + Module.finrank ℝ D = Module.finrank ℝ E ∧
      Nonempty (SliceChart ψ p k ε)

/-- Restrict an action to an invariant set. -/
@[implicit_reducible]
def invariantSetAction (ψ : SmoothAction D G E M) (U : Set M)
    (hinv : ∀ (g : G) (p : M), p ∈ U → ψ.action g p ∈ U) : MulAction G ↥U where
  smul g p := ⟨ψ.action g p.val, hinv g p.val p.property⟩
  one_smul p := Subtype.ext (ψ.one p.val)
  mul_smul g h p := Subtype.ext (ψ.mul g h p.val)

/-- Corollary 23.8. The orbit of (1,u) has quotient coordinate u. -/
def sliceQuotientSmoothStatement (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) : Prop :=
  let U := s.chart.target
  ∃ hinv : ∀ (g : G) (x : M), x ∈ U → ψ.action g x ∈ U,
    letI : MulAction G ↥U := invariantSetAction ψ U hinv
    let r := MulAction.orbitRel G ↥U
    let Q := Quotient r
    let F := EuclideanSpace ℝ (Fin k)
    ∃ charts : ChartedSpace F Q,
      letI : ChartedSpace F Q := charts
      IsManifold 𝓘(ℝ, F) ∞ Q ∧
      ∃ e : OpenPartialHomeomorph Q F,
        e.source = univ ∧ e.target = Metric.ball 0 ε ∧
        ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm e.target ∧
        ∀ x : ↥U, e (Quotient.mk r x) = (s.chart.symm x.val).2

end CannasHarness.Smooth
