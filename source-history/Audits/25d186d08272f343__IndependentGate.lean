import CannasHarness.Chapter27ActualFixedSymplecticComponents
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace RawActualFixedAtlas
open CannasHarness.Smooth
open Ch27MorseFixed Ch27FixedAtlas Ch27NativePullback
open CannasHarness.Chapter28CompactFixedTangentAverage
section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_actual_native_atlas (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    IsManifold 𝓘(ℝ,actualFixedSpace ψ p) ∞ (connectedComponent p) :=
  actualFixedComponent_isManifold ψ p

theorem raw_actual_overlap_smooth (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q r : ActualFixedComponent ψ p) (x : actualFixedSpace ψ p)
    (hx : x ∈ ((componentOpenChart ψ p q).symm.trans (componentOpenChart ψ p r)).source) :
    ContDiffAt ℝ ∞ (fun z => componentOpenChart ψ p r ((componentOpenChart ψ p q).symm z)) x :=
  componentTransition_contDiffAt ψ p q r x hx

theorem raw_actual_inclusion_smooth (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ContMDiff 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) ∞ (fun q : ActualFixedComponent ψ p => (q.1 : M)) :=
  componentInclusion_contMDiff ψ p

theorem raw_actual_inclusion_injective_jet (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ∀ q : ActualFixedComponent ψ p, Function.Injective
      (mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (fun r : ActualFixedComponent ψ p => (r.1 : M)) q) :=
  componentInclusion_mfderiv_injective ψ p

theorem raw_actual_full_tangent_image (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    ∀ q : ActualFixedComponent ψ p,
      LinearMap.range (mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E)
        (fun r : ActualFixedComponent ψ p => (r.1 : M)) q).toLinearMap =
          fixedVectorSubspace (fixedTangentRepresentation ψ q.1 q.1.2) :=
  componentInclusion_range_eq_fixed ψ p

theorem raw_actual_closed_submanifold [T2Space M]
    (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    ∃ S : ClosedSubmanifold (actualFixedSpace ψ p) (connectedComponent p) E M,
      S.inclusion = fun q : connectedComponent p => (q.1 : M) :=
  ⟨actualFixedClosedSubmanifold ψ p,rfl⟩

theorem raw_actual_symplectic_component (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    ∃ W : SymplecticForm (actualFixedSpace ψ p) (connectedComponent p),
      W.form = Form.pullback (E := actualFixedSpace ψ p)
        (fun q : connectedComponent p => (q.1 : M)) w.form :=
  ⟨actualFixedComponentSymplecticForm ψ w hψ p,rfl⟩

theorem raw_actual_restricted_omega_nondegenerate (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    ∀ q : ActualFixedComponent ψ p, ∀ u : actualFixedSpace ψ p,
      (∀ v : actualFixedSpace ψ p, Form.eval₂ (Form.pullback (E := actualFixedSpace ψ p)
        (fun r : ActualFixedComponent ψ p => (r.1 : M)) w.form) q u v = 0) → u = 0 :=
  actualFixedComponent_pullback_nondegenerate ψ w hψ p
end Original
section GeneralPullback
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem raw_native_degree_zero_pullback (f : N → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (A : Form E M 0) (ha : Form.IsSmooth A) (hc : Form.IsClosed A) :
    Form.IsSmooth (Form.pullback (E := F) f A) ∧ Form.IsClosed (Form.pullback (E := F) f A) :=
  ⟨native_pullback_smooth f hf A ha,native_pullback_closed f hf A ha hc⟩

theorem raw_native_degree_two_pullback (f : N → M) (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f)
    (A : Form E M 2) (ha : Form.IsSmooth A) (hc : Form.IsClosed A) :
    Form.IsSmooth (Form.pullback (E := F) f A) ∧ Form.IsClosed (Form.pullback (E := F) f A) :=
  ⟨native_pullback_smooth f hf A ha,native_pullback_closed f hf A ha hc⟩
end GeneralPullback
#print axioms raw_actual_native_atlas
#print axioms raw_actual_overlap_smooth
#print axioms raw_actual_inclusion_smooth
#print axioms raw_actual_inclusion_injective_jet
#print axioms raw_actual_full_tangent_image
#print axioms raw_actual_closed_submanifold
#print axioms raw_actual_symplectic_component
#print axioms raw_actual_restricted_omega_nondegenerate
#print axioms raw_native_degree_zero_pullback
#print axioms raw_native_degree_two_pullback
end RawActualFixedAtlas
