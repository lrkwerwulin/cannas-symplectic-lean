import CannasHarness.Chapter06RiemannianCompactTubeComplete
import CannasHarness.Chapter06RiemannianMinimizingSubsegments
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Ch06NormalQuotient CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06ActualFullCompactTube
variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

theorem exact_compact_disk_and_nearest_in_original_distance
    {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
    (G : SmoothRiemannianMetric E M) [CompactSpace X] [Nonempty X] (hi : IsEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (ε : ℝ) (g : CompactNativeExponential G (range i))
      (φ : PartialDiffeomorph (ModelWithCorners.prod IF (𝓘(ℝ,Q))) IE
        (ActualNormalTotal (F := F) (E := E) i) M ∞),
      0 < ε ∧
      φ.source = {z | actualNormalMagnitude h G z < ENNReal.ofReal ε} ∧
      φ.target = {y | (⨅ x : range i, originalPiecewiseEDist G (x : M) y) < ENNReal.ofReal ε} ∧
      EqOn φ (fun z => g.toFun (normalMetricToTangent h G z)) φ.source ∧
      (∀ y ∈ φ.target, ∃! x : X, originalPiecewiseEDist G (i x) y =
        (⨅ z : range i, originalPiecewiseEDist G (z : M) y)) ∧
      (∀ y ∈ φ.target, Surjective (mfderiv IE IF (fun w : M => (φ.symm w).proj) y)) ∧
      (∀ y ∈ φ.target, ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ,ℝ) IE ∞ γ (Icc (0:ℝ) 1) ∧
        OriginalNormalizedMinimizer G y (i (φ.symm y).proj) γ ∧
        (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
          intrinsicELength G γ a b = originalPiecewiseEDist G (γ a) (γ b)) ∧
        ∀ η, OriginalNormalizedMinimizer G y (i (φ.symm y).proj) η → EqOn η γ (Icc (0:ℝ) 1)) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  obtain ⟨r,g,φ,hr,hrt,hs,ht,_,hLiteral,_,hNearest,_,hSubm,hGeod⟩ :=
    actual_compact_normal_exp_with_nearest_submersion h G hi
  have hRadius : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hrt.ne
  refine ⟨r.toReal,g,φ,ENNReal.toReal_pos hr.ne' hrt.ne,?_,?_,hLiteral,?_,hSubm,?_⟩
  · rw [hRadius]; exact hs
  · rw [hRadius]; exact ht
  · intro y hy
    exact ⟨(φ.symm y).proj,(hNearest y hy _).2 rfl,fun x hX => (hNearest y hy x).1 hX⟩
  · intro y hy
    obtain ⟨γ,hS,hMin,hU⟩ := (hGeod y hy).2
    exact ⟨γ,hS,hMin,fun _ _ ha hab hb => hMin.minimizes_every_subsegment ha hab hb,hU⟩

theorem avoiding_a_nonemptiness_premise_on_unique_nearest
    {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
    (G : SmoothRiemannianMetric E M) [CompactSpace X] (hi : IsEmbedding i) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r < (⊤ : ℝ≥0∞) ∧
      ∀ y : M, originalEDistanceTo G (range i) y < r →
        ∃! x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y :=
  actual_unique_nearest_compact h G hi

#print axioms exact_compact_disk_and_nearest_in_original_distance
#print axioms avoiding_a_nonemptiness_premise_on_unique_nearest
end CannasAudit.Ch06ActualFullCompactTube
