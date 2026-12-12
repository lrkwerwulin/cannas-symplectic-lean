import CannasHarness.Chapter06EuclideanNearestPoint
import CannasHarness.CodexAIGCAnnulusAndProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06EpsilonNeighborhoodComplete
open Ch06EuclideanNormalGeometry Ch06EuclideanUniformNormalTube Ch06EuclideanNearestPoint
open Ch06NormalProjectionSubmersion Ch09GeneralNormalAtlas
variable {n : ℕ} {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]

/-- ORIGINAL Theorem6.6, exactly the unchanged historical statement.
Every sufficiently close point has a unique ACTUAL distance minimizer;
the projection has genuine native smooth local representatives with
surjective ACTUAL derivatives, and its whole joining segment remains
in the ORIGINAL epsilon-distance neighborhood. Empty N and n=0 are
included. No radius, atlas, nearest-point, orthogonality, inverse,
image-equality or submersion witness is assumed. -/
theorem nearest_point_neighborhood_6_6
    (S : ClosedSubmanifold F N (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    nearestPointNeighborhoodStatement S := by
  let E := EuclideanSpace ℝ (Fin n)
  let IE := 𝓘(ℝ,E)
  let IF := 𝓘(ℝ,F)
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    let U : Set E := {p | ∃ q : N, dist p (S.inclusion q) < (1:ℝ)}
    let proj : U → N := fun p => Classical.choose p.property
    refine ⟨1,by norm_num,proj,?_,?_,?_⟩
    · intro p
      exact isEmptyElim (proj p)
    · intro p
      exact isEmptyElim (proj p)
    · intro p
      exact isEmptyElim (proj p)
  · letI := hN
    letI := nativeAtlas S euclideanMetric
    letI := native_manifold S euclideanMetric
    obtain ⟨ε,hε,e,hs,he⟩ := exists_uniform_normal_exp S
    let U : Set E := distanceNeighborhood S ε
    let proj : U → N := fun p => (e.symm p.1).1.1
    have htarget : e.target = U := normal_exp_target_eq S ε e hs he
    have hpT (p : U) : p.1 ∈ e.target := htarget.symm ▸ p.property
    have hUV : e.target ⊆ U := by rw [htarget]
    refine ⟨ε,hε,proj,?_,?_,?_⟩
    · intro p q
      exact minimizer_iff_inverse_base S ε e hs he p.1 (hpT p) q
    · intro p
      let f : E → N := fun y => (e.symm y).1.1
      have hSmooth : ContMDiffOn IE IF ∞ f e.target := by
        intro y hy
        exact ((inverse_projection_submersion S euclideanMetric e y hy).1).contMDiffWithinAt
      refine ⟨e.target,hUV,e.open_target,hpT p,f,hSmooth,?_,?_⟩
      · intro y
        rfl
      · exact (inverse_projection_submersion S euclideanMetric e p.1 (hpT p)).2
    · intro p t ht
      have hmin : ∀ r : N, dist p.1 (S.inclusion (proj p)) ≤ dist p.1 (S.inclusion r) :=
        (minimizer_iff_inverse_base S ε e hs he p.1 (hpT p) (proj p)).mpr rfl
      obtain ⟨r,hr⟩ := p.property
      have hpball : p.1 ∈ Metric.ball (S.inclusion (proj p)) ε := (hmin r).trans_lt hr
      have hqball : S.inclusion (proj p) ∈ Metric.ball (S.inclusion (proj p)) ε := by
        simpa only [Metric.mem_ball,dist_self] using hε
      have hseg := (convex_ball (S.inclusion (proj p)) ε) hpball hqball
        (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=(1:ℝ))
      exact ⟨proj p,hseg⟩

#print axioms nearest_point_neighborhood_6_6
end CannasHarness.Smooth.Ch06EpsilonNeighborhoodComplete
