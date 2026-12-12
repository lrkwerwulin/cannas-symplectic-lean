import CannasHarness.Chapter27FixedDerivativeConjugacy
import CannasHarness.Chapter27ActualFixedComponents
import CannasHarness.Chapter27HaarFixedSymplecticTangent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace RawFixedGlobal
open CannasHarness.Smooth
open Ch27MorseFixed Ch27FixedConjugacy Ch27FixedComponents Ch27HaarFixedTangent Ch27MorseGenerator
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart
section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original action -> constructed chart and ACTUAL derivative conjugacy
at every genuine nearby fixed point; no chart/conjugacy witness input. -/
theorem raw_actual_derivative_conjugacy (ψ : SmoothAction D G E M)
    (p : M) (hp : ∀ g, ψ.action g p = p) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ∀ q ∈ e.source, ∀ hqf : ∀ g, ψ.action g q = q,
        ∃ L : E ≃L[ℝ] E,
          (∀ v, L v = (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q) v) ∧
          ∀ g v, L (fixedTangentRepresentation ψ q hqf g v) =
            fixedTangentRepresentation ψ p hp g (L v) := by
  obtain ⟨e,hpE,_hs,hzero,he,hi,_hinv,heq,_hc,_hj⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  refine ⟨e,hpE,hzero,?_⟩
  intro q hq hqf
  let L : E ≃L[ℝ] E := (Ch27ActualMomentCoordinates.nativePartialChart_mDifferentiable e he hi).mfderiv hq
  exact ⟨L,fun _ => rfl,actual_fixed_derivative_intertwines ψ _ e he heq q hq hqf⟩

theorem raw_original_rank_locally_constant (ψ : SmoothAction D G E M) :
    IsLocallyConstant (fun p : originalFixedSet ψ =>
      Module.finrank ℝ (fixedVectorSubspace (fixedTangentRepresentation ψ p p.2))) :=
  actualFixedDimension_locallyConstant ψ

theorem raw_original_rank_component (ψ : SmoothAction D G E M)
    (p q : originalFixedSet ψ) (hq : q ∈ connectedComponent p) :
    Module.finrank ℝ (fixedVectorSubspace (fixedTangentRepresentation ψ q q.2)) =
      Module.finrank ℝ (fixedVectorSubspace (fixedTangentRepresentation ψ p p.2)) :=
  actualFixedDimension_on_component ψ p q hq

theorem raw_actual_fixed_local_connected (ψ : SmoothAction D G E M) :
    LocallyConnectedSpace {p : M // ∀ g, ψ.action g p = p} :=
  actualFixedSet_locallyConnected ψ

theorem raw_actual_component_open (ψ : SmoothAction D G E M)
    (p : originalFixedSet ψ) : IsOpen (connectedComponent p) :=
  actualFixedComponent_open ψ p

theorem raw_actual_fixed_finite [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) :
    Finite (ConnectedComponents {p : M // ∀ g, ψ.action g p = p}) :=
  actualFixedComponents_finite ψ

theorem raw_original_critical_finite [FiniteDimensional ℝ E] [PreconnectedSpace G]
    [T2Space M] [CompactSpace M] (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    Finite (ConnectedComponents {p : M //
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0}) :=
  actualCircleCriticalComponents_finite ψ w μ hμ hdim X hX

theorem raw_original_fixed_symplectic [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (p : M) (hp : ∀ g, ψ.action g p = p)
    (u : fixedVectorSubspace (fixedTangentRepresentation ψ p hp))
    (hu : ∀ v : fixedVectorSubspace (fixedTangentRepresentation ψ p hp),
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p) ![(u : E),(v : E)] = 0) : u = 0 :=
  original_fixed_tangent_nondegenerate ψ w hψ p hp u hu
end Original
section Linear
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem raw_haar_actual_fixed (R : G →* (E ≃L[ℝ] E)) (v : E) :
    ∀ g, R g (haarFixedProjection R v) = haarFixedProjection R v :=
  haarFixedProjection_mem R v

theorem raw_haar_actual_left_inverse [FiniteDimensional ℝ E]
    (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun g => (R g).toContinuousLinearMap)) :
    (haarFixedProjectionCLM R hR).comp (fixedVectorSubspace R).subtypeL =
      ContinuousLinearMap.id ℝ (fixedVectorSubspace R) := by
  apply ContinuousLinearMap.ext
  intro v
  exact haarFixedProjectionCLM_fixed R hR v
end Linear
#print axioms raw_actual_derivative_conjugacy
#print axioms raw_original_rank_locally_constant
#print axioms raw_original_rank_component
#print axioms raw_actual_fixed_local_connected
#print axioms raw_actual_component_open
#print axioms raw_actual_fixed_finite
#print axioms raw_original_critical_finite
#print axioms raw_original_fixed_symplectic
#print axioms raw_haar_actual_fixed
#print axioms raw_haar_actual_left_inverse
end RawFixedGlobal
