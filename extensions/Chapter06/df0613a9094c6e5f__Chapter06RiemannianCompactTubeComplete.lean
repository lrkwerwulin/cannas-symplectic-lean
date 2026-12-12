import CannasHarness.Chapter06RiemannianCompactNearestProjection
import CannasHarness.Chapter06RiemannianNormalProjectionSubmersion

/-! Final exact compact tubular consequences, including the empty
submanifold convention, unique minimizing points, the actual smooth
retraction, and surjectivity of its manifold derivative. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [IsManifold IF ∞ X] [T2Space M] in
theorem empty_submanifold_distance_tube [IsEmpty X] (i : X → M) (G : SmoothRiemannianMetric E M)
    (d : ℝ≥0∞) : {y : M | originalEDistanceTo G (range i) y < d} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro y hy
  have hInf : originalEDistanceTo G (range i) y = ⊤ := by
    unfold originalEDistanceTo
    apply iInf_eq_top.2
    intro x
    obtain ⟨u,_⟩ := x.prop
    exact isEmptyElim u
  exact (not_top_lt (a := d)) (hInf ▸ hy)

include h in
theorem actual_unique_nearest_compact [CompactSpace X] (hi : IsEmbedding i) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < (⊤ : ℝ≥0∞) ∧
      ∀ y : M, originalEDistanceTo G (range i) y < d →
        ∃! x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y := by
  classical
  by_cases hX : Nonempty X
  · letI := hX
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    obtain ⟨d,_,e,hd,hdf,_,ht,_,_,_,hn,_,_⟩ := exists_actual_compact_nearest_tube h G hi
    refine ⟨d,hd,hdf,?_⟩
    intro y hy
    have hyt : y ∈ e.target := ht.symm ▸ hy
    exact ⟨(e.symm y).proj,(hn y hyt _).2 rfl,fun x hx => (hn y hyt x).1 hx⟩
  · letI : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨1,by simp,by simp,?_⟩
    intro y hy
    have hu := empty_submanifold_distance_tube i G 1
    exact ((show y ∈ (∅ : Set M) from hu ▸ hy).elim)

theorem actual_compact_normal_exp_with_nearest_submersion [CompactSpace X] [Nonempty X] (hi : IsEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (d : ℝ≥0∞) (g : CompactNativeExponential G (range i))
      (e : PartialDiffeomorph IN IE NB M ∞),
      0 < d ∧ d < (⊤ : ℝ≥0∞) ∧
      e.source = {z : NB | actualNormalMagnitude h G z < d} ∧
      e.target = {y : M | originalEDistanceTo G (range i) y < d} ∧
      e.source ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      EqOn e (g.toFun ∘ normalMetricToTangent h G) e.source ∧
      (∀ x : X, i x ∈ e.target ∧ (e.symm (i x)).proj = x) ∧
      (∀ y ∈ e.target, ∀ x : X,
        originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ↔ x = (e.symm y).proj) ∧
      ContMDiffOn IE IF ∞ (fun y : M => (e.symm y).proj) e.target ∧
      (∀ y ∈ e.target, Surjective (mfderiv IE IF (fun w : M => (e.symm w).proj) y)) ∧
      (∀ y ∈ e.target, originalEDistanceTo G (range i) y = actualNormalMagnitude h G (e.symm y) ∧
        OriginalUniqueSmoothGeodesic G y (i (e.symm y).proj)) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  obtain ⟨d,g,e,hd,hdf,hs,ht,hDom,hEq,hZero,hNearest,hSmooth,hGeod⟩ := exists_actual_compact_nearest_tube h G hi
  refine ⟨d,g,e,hd,hdf,hs,ht,hDom,hEq,?_,hNearest,hSmooth,?_,hGeod⟩
  · intro x
    obtain ⟨hz,hEx⟩ := hZero x
    exact ⟨hEx ▸ e.toPartialEquiv.map_source hz,
      congrArg Bundle.TotalSpace.proj (hEx ▸ e.toPartialEquiv.left_inv hz)⟩
  · intro y hy
    exact nearest_projection_surjective_derivative h e hy

#print axioms empty_submanifold_distance_tube
#print axioms actual_unique_nearest_compact
#print axioms actual_compact_normal_exp_with_nearest_submersion
end CannasHarness.Smooth.Ch06RiemannianCoordinates
