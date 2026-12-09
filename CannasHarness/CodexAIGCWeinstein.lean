import CannasHarness.CodexAIGCLagrangian
import CannasHarness.CodexAIGCCohomology

/-!
# Weinstein neighborhoods and nearby Lagrangians

Cannas da Silva, Lectures 9–12. The C¹ neighborhood is expressed by
uniform entourages of the maps and their tangent maps on compact sets.
-/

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

/-- The zero section of the cotangent bundle. -/
def cotangentZero (p : N) : CotangentBundle F N := ⟨p, 0⟩

/-- Theorem 9.3 (Weinstein tubular neighborhood). -/
def weinsteinCotangentNeighborhoodStatement [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) : Prop :=
  IsLagrangianSubmanifold w S →
  ∃ e : OpenPartialHomeomorph (CotangentBundle F N) M,
    range (cotangentZero (F := F) (N := N)) ⊆ e.source ∧
    range S.inclusion ⊆ e.target ∧
    (∀ p : N, e (cotangentZero p) = S.inclusion p) ∧
    ContMDiffOn 𝓘(ℝ, CotangentModel F) 𝓘(ℝ, E) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CotangentModel F) ∞ e.symm e.target ∧
    ∀ q ∈ e.source,
      (Form.pullback (E := CotangentModel F) e w.form :
        Form (CotangentModel F) (CotangentBundle F N) 2) q =
      canonicalCotangentForm (E := F) (M := N) q

/-- A basic C¹ neighborhood of a map from a compact manifold. -/
def C1Near (V : Set (M × M)) (K : Set (TangentBundle 𝓘(ℝ, F) N))
    (W : Set (TangentBundle 𝓘(ℝ, E) M × TangentBundle 𝓘(ℝ, E) M)) (f g : N → M) : Prop :=
  (∀ p : N, (f p, g p) ∈ V) ∧
  ∀ q ∈ K, (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) f q, tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) g q) ∈ W

/-- Theorem 9.6. The first real de Rham cohomology vanishes. -/
def nearbySymplectomorphismsFixedPointsStatement [CompactSpace M]
    (w : SymplecticForm E M) (u : UniformSpace M)
    (ut : UniformSpace (TangentBundle 𝓘(ℝ, E) M)) : Prop :=
  u.toTopologicalSpace = (inferInstance : TopologicalSpace M) →
  ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ, E) M)) →
  Subsingleton (DeRhamCohomology E M univ 1) →
    ∃ V ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ, E) M), IsCompact K ∧
      ∃ W ∈ ut.uniformity,
        ∀ f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsSymplectomorphism w w f →
          C1Near (E := E) (F := E) V K W f id →
          ∃ x y : M, x ≠ y ∧ f x = x ∧ f y = y

/-- Theorem 9.7. Nearby submanifolds use the C¹ topology of embeddings,
with the given compact Lagrangian as the common parametrizing manifold. -/
def nearbyLagrangianIntersectionsStatement [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle 𝓘(ℝ, E) M)) : Prop :=
  u.toTopologicalSpace = (inferInstance : TopologicalSpace M) →
  ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ, E) M)) →
  Subsingleton (DeRhamCohomology F N univ 1) → IsLagrangianSubmanifold w S →
    ∃ V ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ, F) N), IsCompact K ∧
      ∃ W ∈ ut.uniformity,
        ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
          C1Near (E := E) (F := F) V K W T.inclusion S.inclusion →
          ∃ x ∈ range T.inclusion ∩ range S.inclusion,
            ∃ y ∈ range T.inclusion ∩ range S.inclusion, x ≠ y

/-- Corollary 12.9. Paths in the compatible locus are continuous in
the compact-open coordinate topology for fields of tangent endomorphisms. -/
def compatibleAlmostComplexPathConnectedStatement [T2Space M] [SecondCountableTopology M]
    (w : SymplecticForm E M) : Prop :=
  (∃ J : AlmostComplexStructure E M, J.IsCompatible w) ∧
  ∀ J₀ J₁ : AlmostComplexStructure E M, J₀.IsCompatible w → J₁.IsCompatible w →
    ∃ J : ℝ → AlmostComplexStructure E M,
      J 0 = J₀ ∧ J 1 = J₁ ∧ (∀ t ∈ timeInterval, (J t).IsCompatible w) ∧
      ∀ p : M, ContinuousOn
        (fun ty : ℝ × E ↦ TangentEndomorphism.inChart (J ty.1).endomorphism p ty.2)
        (timeInterval ×ˢ (chartAt E p).target)

end CannasHarness.Smooth
