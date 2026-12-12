import CannasHarness.Chapter06EpsilonNeighborhoodComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasEpsilonRaw
open CannasHarness.Smooth
open Ch06EuclideanNormalGeometry Ch06EuclideanUniformNormalTube Ch06EuclideanNearestPoint
variable {n : ℕ} {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]

/-- The unchanged canonical6.6, not a new conditional wrapper. -/
theorem raw_literal (S : ClosedSubmanifold F N (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    nearestPointNeighborhoodStatement S :=
  Ch06EpsilonNeighborhoodComplete.nearest_point_neighborhood_6_6 S

/-- Direct literal ALL clauses, without hiding an assumed radius, map,
minimum, chart, inverse or surjective differential in the hypotheses. -/
theorem raw_expanded (S : ClosedSubmanifold F N (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    let E := EuclideanSpace ℝ (Fin n)
    ∃ ε : ℝ, 0 < ε ∧
      let U : Set E := {p | ∃ q : N, dist p (S.inclusion q) < ε}
      ∃ π : U → N,
        (∀ p : U, ∀ q : N,
          (∀ r : N, dist p.1 (S.inclusion q) ≤ dist p.1 (S.inclusion r)) ↔ q = π p) ∧
        (∀ p : U, ∃ V : Set E, ∃ hv : V ⊆ U,
          IsOpen V ∧ p.1 ∈ V ∧
          ∃ f : E → N, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f V ∧
            (∀ x : V, f x.1 = π ⟨x.1,hv x.2⟩) ∧
            Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p.1)) ∧
        ∀ p : U, ∀ t ∈ Icc (0:ℝ) 1,
          (1-t) • p.1 + t • S.inclusion (π p) ∈ U :=
  Ch06EpsilonNeighborhoodComplete.nearest_point_neighborhood_6_6 S

/-- Empty N remains in the faithful original scope. -/
theorem raw_empty [IsEmpty N]
    (S : ClosedSubmanifold F N (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    nearestPointNeighborhoodStatement S :=
  Ch06EpsilonNeighborhoodComplete.nearest_point_neighborhood_6_6 S

/-- No positive ambient dimension is inserted. -/
theorem raw_zero_dimension
    (S : ClosedSubmanifold F N (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) :
    nearestPointNeighborhoodStatement S :=
  Ch06EpsilonNeighborhoodComplete.nearest_point_neighborhood_6_6 S

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The printed proof's exact source and target, for the literal q+v map. -/
theorem raw_exact_exp_diagram [Nonempty N] (S : ClosedSubmanifold F N E E) :
    letI := Ch09GeneralNormalAtlas.nativeAtlas S euclideanMetric
    ∃ ε : ℝ, 0 < ε ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) (OrthogonalNormalBundle S euclideanMetric) E ∞,
        e.source = normalBall S ε ∧ e.target = distanceNeighborhood S ε ∧
          ∀ z, e z = S.inclusion z.1.1 + (show E from z.1.2.snd) := by
  letI := Ch09GeneralNormalAtlas.nativeAtlas S euclideanMetric
  obtain ⟨ε,hε,e,hs,he⟩ := exists_uniform_normal_exp S
  exact ⟨ε,hε,e,hs,normal_exp_target_eq S ε e hs he,he⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- Attainment is a consequence of compactness, not an assumed selector. -/
theorem raw_attainment [Nonempty N] (S : ClosedSubmanifold F N E E) (p : E) :
    ∃ q : N, ∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r) :=
  exists_distance_minimizer S p

omit [FiniteDimensional ℝ F] [CompactSpace N] [FiniteDimensional ℝ E] in
/-- A genuine minimizing point has the actual standard-orthogonal
normal vector. This is a Fermat consequence, not a normality premise. -/
theorem raw_fermat (S : ClosedSubmanifold F N E E) (p : E) (q : N)
    (hq : ∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r)) :
    ∀ u : F, inner ℝ (p-S.inclusion q) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) S.inclusion q u) = 0 :=
  minimizer_normal S p q hq

omit [CompactSpace N] in
/-- Actual original normal projection is native submersive at every
vector, not merely at zero; all chart inverses are constructed. -/
theorem raw_submersion (S : ClosedSubmanifold F N E E)
    (z : OrthogonalNormalBundle S euclideanMetric) :
    letI := Ch09GeneralNormalAtlas.nativeAtlas S euclideanMetric
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F)
      (fun w : OrthogonalNormalBundle S euclideanMetric => w.1.1) z) :=
  Ch06NormalProjectionSubmersion.native_projection_surjective S euclideanMetric z
end General
#print axioms raw_literal
#print axioms raw_expanded
#print axioms raw_empty
#print axioms raw_zero_dimension
#print axioms raw_exact_exp_diagram
#print axioms raw_attainment
#print axioms raw_fermat
#print axioms raw_submersion
end CannasEpsilonRaw
