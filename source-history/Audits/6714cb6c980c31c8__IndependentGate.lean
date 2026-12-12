import CannasHarness.Chapter09NearbyLagrangianIntersectionsRepaired
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Repaired97RawAudit
open Ch09H1ActualPrimitive Ch09ZeroFormExtrema Ch09NearbyLagrangianIntersectionsRepaired
theorem raw_boundary_has_actual_primitive {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ,E) ∞ N]
 (k : ℕ) (A : Form E N (k+1))
    (hA : A ∈ deRhamBoundaries E N univ (k+1)) :
    ∃ B : Form E N k, Form.IsSmoothOn B univ ∧ A = B.exteriorDerivative :=
  boundary_has_actual_primitive k A hA

theorem raw_h1_zero_actual_primitive {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ,E) ∞ N]

    (hH : Subsingleton (DeRhamCohomology E N univ 1))
    (μ : Form E N 1) (hμ : μ.IsSmooth) (hClosed : μ.IsClosed) :
    ∃ B : Form E N 0, B.IsSmooth ∧ B.exteriorDerivative = μ :=
  h1_zero_actual_primitive hH μ hμ hClosed

theorem raw_scalar_continuous {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
 (B : Form E N 0) (hB : B.IsSmooth) : Continuous (scalar B) :=
  scalar_continuous B hB

theorem raw_exterior_zero_at_min {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
 (B : Form E N 0) (p : N)
    (hMin : IsMinOn (scalar B) univ p) : B.exteriorDerivative p = 0 :=
  exterior_zero_at_min B p hMin

theorem raw_exterior_zero_at_max {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
 (B : Form E N 0) (p : N)
    (hMax : IsMaxOn (scalar B) univ p) : B.exteriorDerivative p = 0 :=
  exterior_zero_at_max B p hMax

theorem raw_compact_nontrivial_two_exterior_zeros {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
 [CompactSpace N] [Nontrivial N]
    (B : Form E N 0) (hB : B.IsSmooth) :
    ∃ p q : N, p ≠ q ∧ B.exteriorDerivative p = 0 ∧ B.exteriorDerivative q = 0 :=
  compact_nontrivial_two_exterior_zeros B hB

theorem raw_h1_zero_two_oneform_zeros {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace N] [ChartedSpace E N]
 [IsManifold 𝓘(ℝ,E) ∞ N] [CompactSpace N] [Nontrivial N]
    (hH : Subsingleton (DeRhamCohomology E N univ 1))
    (μ : Form E N 1) (hμ : μ.IsSmooth) (hClosed : μ.IsClosed) :
    ∃ p q : N, p ≠ q ∧ μ p = 0 ∧ μ q = 0 :=
  h1_zero_two_oneform_zeros hH μ hμ hClosed

/-- Full LITERAL conclusion, not an alias to a supplied graph, exactness
or an abstract intersection theorem. Nontrivial is explicit. -/
theorem raw_literal_repaired_9_7 {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nontrivial N]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M))
    (hu : u.toTopologicalSpace = (inferInstance : TopologicalSpace M))
    (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ,E) M)))
    (hH : Subsingleton (DeRhamCohomology F N univ 1)) (hLag : IsLagrangianSubmanifold w S) :
    ∃ V ∈ u.uniformity, ∃ K : Set (TangentBundle 𝓘(ℝ,F) N), IsCompact K ∧ ∃ W ∈ ut.uniformity,
      ∀ T : ClosedSubmanifold F N E M, IsLagrangianSubmanifold w T →
        C1Near V K W T.inclusion S.inclusion →
        ∃ x ∈ range T.inclusion ∩ range S.inclusion,
          ∃ y ∈ range T.inclusion ∩ range S.inclusion, x ≠ y :=
  repaired_nearby_lagrangian_intersections_9_7 S w u ut hu hut hH hLag

#print axioms raw_boundary_has_actual_primitive
#print axioms raw_h1_zero_actual_primitive
#print axioms raw_scalar_continuous
#print axioms raw_exterior_zero_at_min
#print axioms raw_exterior_zero_at_max
#print axioms raw_compact_nontrivial_two_exterior_zeros
#print axioms raw_h1_zero_two_oneform_zeros
#print axioms raw_literal_repaired_9_7
end CannasHarness.Smooth.Repaired97RawAudit
