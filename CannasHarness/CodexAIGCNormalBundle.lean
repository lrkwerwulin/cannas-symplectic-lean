import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCSelectedStatements

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- The orthogonal representative model of TₓM/TₓN, using an auxiliary metric. -/
def orthogonalNormalFiber (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) : Submodule ℝ E :=
  let b : LinearMap.BilinForm ℝ E := (g.metric (S.inclusion p)).bilinear
  let di : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p
  { carrier := {v | ∀ u : F, b v (di u) = 0}
    zero_mem' := by intro u; simp
    add_mem' := by
      intro v w hv hw u
      change b (v + w) (di u) = 0
      rw [map_add, LinearMap.add_apply, hv u, hw u, add_zero]
    smul_mem' := by
      intro r v hv u
      change b (r • v) (di u) = 0
      rw [map_smul, LinearMap.smul_apply, hv u, smul_zero] }

/-- The normal bundle has the topology of the corresponding subbundle of the
pullback of TM to N. The first coordinate is the point of N. -/
abbrev OrthogonalNormalBundle (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :=
  {q : N × TangentBundle 𝓘(ℝ, E) M //
    q.2.proj = S.inclusion q.1 ∧ q.2.snd ∈ orthogonalNormalFiber S g q.1}

/-- Insert a normal vector above its base point. -/
def orthogonalNormalPoint {S : ClosedSubmanifold F N E M} {g : SmoothRiemannianMetric E M}
    (p : N) (v : orthogonalNormalFiber S g p) : OrthogonalNormalBundle S g :=
  ⟨(p, ⟨S.inclusion p, v.1⟩), rfl, v.2⟩

/-- Describe the canonical smooth structure by requiring the bundle inclusion
to be an immersion. Its topology is already fixed by the subspace above. -/
def IsOrthogonalNormalAtlas (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    [ChartedSpace E (OrthogonalNormalBundle S g)] : Prop :=
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F).prod I.tangent
  let ι := fun q : OrthogonalNormalBundle S g ↦ q.1
  ContMDiff I J ∞ ι ∧ ∀ p, Function.Injective (mfderiv I J ι p)

/-- Theorems 6.5 and 9.2. The convex variant specifies convex intersection
with each normal fibre. Both versions agree with the zero section. -/
def normalTubularStatement (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    [ChartedSpace E (OrthogonalNormalBundle S g)]
    [IsManifold 𝓘(ℝ, E) ∞ (OrthogonalNormalBundle S g)] (fiberwiseConvex : Bool) : Prop :=
  let I := 𝓘(ℝ, E)
  IsOrthogonalNormalAtlas S g →
    ∃ e : OpenPartialHomeomorph (OrthogonalNormalBundle S g) M,
      (∀ p : N, orthogonalNormalPoint (S := S) (g := g) p 0 ∈ e.source ∧
        e (orthogonalNormalPoint (S := S) (g := g) p 0) = S.inclusion p) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (fiberwiseConvex = true → ∀ p : N,
        Convex ℝ {v : orthogonalNormalFiber S g p | orthogonalNormalPoint p v ∈ e.source})

/-- The convex tubular neighborhood conclusion of Theorem 6.5. -/
def convexNormalTubularStatement (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) : Prop :=
  ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
    letI := a
    ∃ _ : IsManifold 𝓘(ℝ, E) ∞ (OrthogonalNormalBundle S g),
      IsOrthogonalNormalAtlas S g ∧ normalTubularStatement S g true

/-- The standard tubular neighborhood conclusion of Theorem 9.2. -/
def standardNormalTubularStatement (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) : Prop :=
  ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
    letI := a
    ∃ _ : IsManifold 𝓘(ℝ, E) ∞ (OrthogonalNormalBundle S g),
      IsOrthogonalNormalAtlas S g ∧ normalTubularStatement S g false

/-- Theorem 9.1. The bundle identification is the fibrewise linear map
[v] ↦ ω(v, di(·)). Since the tangent space is Lagrangian, the pairing
depends only on the normal class. -/
def lagrangianNormalCotangentStatement (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M) : Prop :=
  IsLagrangianSubmanifold w S →
  ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
    letI := a
    ∃ _ : IsManifold 𝓘(ℝ, E) ∞ (OrthogonalNormalBundle S g),
      IsOrthogonalNormalAtlas S g ∧
        ∃ (e : OrthogonalNormalBundle S g ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, CotangentModel F)⟯ CotangentBundle F N)
          (L : ∀ p : N, orthogonalNormalFiber S g p ≃ₗ[ℝ] CotangentFiber F N p),
          ∀ (p : N) (v : orthogonalNormalFiber S g p),
            e (orthogonalNormalPoint p v) = ⟨p, L p v⟩ ∧ ∀ u : F,
              L p v u = Form.eval₂ w.form (S.inclusion p) v.1
                (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p u)

end CannasHarness.Smooth
