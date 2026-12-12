import CannasHarness.Chapter27OriginalCircleQuadraticNormalForm
import CannasHarness.Chapter27ActualFixedComponents
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27OriginalCriticalValues
open Ch27NonlinearNormal Ch27MorseFixed Ch27MorseGenerator Ch27FixedComponents
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual critical values of the ORIGINAL native scalar component. -/
def originalCircleCriticalValues (μ : M → D →L[ℝ] ℝ) (X : D) : Set ℝ :=
  (fun q => μ q X) '' momentCriticalSet (E := E) μ X

/-- The true original scalar function is constant along each actual
connected component of the original inherited-topology critical locus. -/
theorem original_circle_critical_component_constant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p q : momentCriticalSet (E := E) μ X) (hq : q ∈ connectedComponent p) :
    μ (q : M) X = μ (p : M) X :=
  (original_circle_critical_values_locallyConstant ψ w μ hμ hdim X hX).apply_eq_of_isPreconnected
    isConnected_connectedComponent.isPreconnected hq mem_connectedComponent

/-- Compact original circle manifold: the actual image of the native
critical set is finite. This is PROVED from genuine local constancy
of the original function on the compact critical locus, not supplied
as a finite list of critical components or values. -/
theorem original_circle_critical_values_finite [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    (originalCircleCriticalValues (E := E) μ X).Finite := by
  have hclosed : IsClosed (momentCriticalSet (E := E) μ X) := by
    rw [actualCircleCriticalSet_eq_fixed ψ w μ hμ hdim X hX]
    exact originalFixedSet_closed ψ
  letI : CompactSpace (momentCriticalSet (E := E) μ X) := isCompact_iff_compactSpace.mp hclosed.isCompact
  have h := (original_circle_critical_values_locallyConstant ψ w μ hμ hdim X hX).range_finite
  have heq : originalCircleCriticalValues (E := E) μ X =
      range (fun q : momentCriticalSet (E := E) μ X => μ (q : M) X) := by
    ext t
    constructor
    · rintro ⟨q,hq,he⟩
      exact ⟨⟨q,hq⟩,he⟩
    · rintro ⟨q,he⟩
      exact ⟨q,q.2,he⟩
  rwa [heq]

/-- Every actual critical value has an actual closed buffered band
containing NO other critical value. Endpoints are genuinely regular.
This is the finite-critical-level scheduling fact, not a flow/handle
crossing theorem. -/
theorem original_circle_isolated_critical_band [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (c : ℝ) (hc : c ∈ originalCircleCriticalValues (E := E) μ X) :
    ∃ ε : ℝ, 0 < ε ∧
      originalCircleCriticalValues (E := E) μ X ∩ Icc (c-ε) (c+ε) = {c} := by
  let V := originalCircleCriticalValues (E := E) μ X
  have hfin : V.Finite := original_circle_critical_values_finite ψ w μ hμ hdim X hX
  have hU : IsOpen (V \ {c})ᶜ := (hfin.subset (sdiff_subset : V \ {c} ⊆ V)).isClosed.isOpen_compl
  have hc0 : c ∈ (V \ {c})ᶜ := by simp
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU c hc0
  refine ⟨r/2,by positivity,?_⟩
  ext t
  constructor
  · rintro ⟨ht,htI⟩
    have hrad : t ∈ ball c r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor
      · linarith [htI.1]
      · linarith [htI.2]
    have hnd := hsub hrad
    by_contra hne
    exact hnd ⟨ht,hne⟩
  · intro ht
    rw [mem_singleton_iff.mp ht]
    exact ⟨hc,by constructor <;> linarith⟩

#print axioms originalCircleCriticalValues
#print axioms original_circle_critical_component_constant
#print axioms original_circle_critical_values_finite
#print axioms original_circle_isolated_critical_band
end CannasHarness.Smooth.Ch27OriginalCriticalValues
