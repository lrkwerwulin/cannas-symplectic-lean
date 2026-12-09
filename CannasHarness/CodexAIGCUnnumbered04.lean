import CannasHarness.CodexAIGCLagrangian

/-!
# Generating functions for symplectomorphisms

Cannas da Silva, §§4.1–4.2, printed pp. 22–23 (PDF pp. 30–31).
The relation is defined on the actual cotangent bundles. The second
covector has the sign imposed by fiber negation in §4.1.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The covector obtained by differentiating while holding the second point fixed. -/
def generatingPartialLeft (f : M × N → ℝ) (x : M) (y : N) : CotangentFiber E M x :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x' ↦ f (x', y)) x

/-- The covector obtained by differentiating while holding the first point fixed. -/
def generatingPartialRight (f : M × N → ℝ) (x : M) (y : N) : CotangentFiber F N y :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (fun y' ↦ f (x, y')) y

/-- The relation between the two cotangent bundles obtained from the graph
of the differential, with negation on the second cotangent fiber. -/
def generatingCotangentRelation (f : M × N → ℝ) :
    Set (CotangentBundle E M × CotangentBundle F N) :=
  {pq | pq.1.snd = generatingPartialLeft f pq.1.proj pq.2.proj ∧
        pq.2.snd = -generatingPartialRight f pq.1.proj pq.2.proj}

/-- The graph condition is equivalent to the two signed cotangent equations
of §4.2. This concerns the literal graph, not merely the two base maps. -/
theorem generatingCotangentRelation_eq_graph_iff (f : M × N → ℝ)
    (φ : CotangentBundle E M → CotangentBundle F N) :
    generatingCotangentRelation f = Set.range (fun p ↦ (p, φ p)) ↔
      ∀ (p : CotangentBundle E M) (q : CotangentBundle F N),
        (φ p = q ↔
          p.snd = generatingPartialLeft f p.proj q.proj ∧
          q.snd = -generatingPartialRight f p.proj q.proj) := by
  have mem_graph (p : CotangentBundle E M) (q : CotangentBundle F N) :
      (p, q) ∈ Set.range (fun a ↦ (a, φ a)) ↔ φ p = q := by
    constructor
    · rintro ⟨a, ha⟩
      have hp : a = p := congrArg Prod.fst ha
      have hq : φ a = q := congrArg Prod.snd ha
      exact hp ▸ hq
    · intro h
      exact ⟨p, Prod.ext rfl h⟩
  constructor
  · intro h p q
    rw [← mem_graph p q, ← h]
    rfl
  · intro h
    apply Set.ext
    rintro ⟨p, q⟩
    rw [mem_graph p q]
    exact (h p q).symm

/-- Section 4.2, typed statement of the generation claim: when a smooth
function gives the literal graph of a diffeomorphism under the signed
relation, that diffeomorphism preserves the actual canonical two-forms. -/
def generatingCotangentRelationPreservesCanonicalStatement
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f : M × N → ℝ)
    (φ : CotangentBundle E M ≃ₘ⟮𝓘(ℝ, CotangentModel E), 𝓘(ℝ, CotangentModel F)⟯
      CotangentBundle F N) : Prop :=
  ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ f →
    generatingCotangentRelation f = Set.range (fun p ↦ (p, φ p)) →
      Form.pullback (E := CotangentModel E) φ
        (canonicalCotangentForm (E := F) (M := N)) =
        canonicalCotangentForm (E := E) (M := M)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.generatingCotangentRelation_eq_graph_iff
#print axioms CannasHarness.Smooth.generatingCotangentRelationPreservesCanonicalStatement
