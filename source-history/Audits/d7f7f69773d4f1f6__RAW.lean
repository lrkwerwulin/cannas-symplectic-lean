import CannasHarness.Chapter06RiemannianOriginalNoncompactTube
import CannasHarness.Chapter06RiemannianMinimizingSubsegments
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
open Set Function Topology Filter Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Ch06NormalQuotient CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06OriginalNoncompactRiemannianTube
variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

theorem original_variable_foot_radius_with_actual_diffeomorphism
    {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
    [SecondCountableTopology X] [Nonempty X] (hi : IsClosedEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (ε : X → ℝ) (g : CompactNativeExponential G (i '' (univ : Set X)))
      (φ : PartialDiffeomorph (ModelWithCorners.prod IF (𝓘(ℝ,Q))) IE
        (ActualNormalTotal (F := F) (E := E) i) M ∞),
      Continuous ε ∧ (∀ x, 0 < ε x) ∧ Tendsto ε (cocompact X) (𝓝 0) ∧
      φ.source = {z | ENNReal.ofReal (Real.sqrt (originalTangentSquare G (normalMetricToTangent h G z))) <
        ENNReal.ofReal (ε z.proj)} ∧
      φ.target = {y | ∃ x : X, originalPiecewiseEDist G (i x) y =
        (⨅ w : range i, originalPiecewiseEDist G (w : M) y) ∧
        originalPiecewiseEDist G (i x) y < ENNReal.ofReal (ε x)} ∧
      EqOn φ (fun z => g.toFun (normalMetricToTangent h G z)) φ.source ∧
      (∀ x : X, i x ∈ φ.target ∧ (φ.symm (i x)).proj = x) ∧
      (∀ y ∈ φ.target, ∃! x : X, originalPiecewiseEDist G (i x) y =
        (⨅ w : range i, originalPiecewiseEDist G (w : M) y)) ∧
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
  obtain ⟨ε,g,φ,hCont,hp,hDecay,hs,ht,_,hExp,hZero,hNear,_,hSub,hGeo⟩ :=
    actual_noncompact_variable_radius_normal_tube h G hi
  refine ⟨ε,g,φ,hCont,hp,hDecay,hs,ht,hExp,hZero,?_,hSub,?_⟩
  · intro y hy
    exact ⟨(φ.symm y).proj,(hNear y hy _).2 rfl,fun x hx => (hNear y hy x).1 hx⟩
  · intro y hy
    obtain ⟨γ,hS,hM,hU⟩ := (hGeo y hy).2
    exact ⟨γ,hS,hM,fun _ _ ha hab hb => hM.minimizes_every_subsegment ha hab hb,hU⟩

#print axioms original_variable_foot_radius_with_actual_diffeomorphism
end CannasAudit.Ch06OriginalNoncompactRiemannianTube
