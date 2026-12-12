import CannasHarness.Chapter28ActualOriginalCircleSupportingMax

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Module Topology
open scoped ContDiff Manifold
namespace RawActualOriginalCircleSupportingMax
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalCircleSupportingMax

variable {E G M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

theorem raw_original_circle_support (ψ:SmoothAction ℝ G E M)
    (Ω:SymplecticForm E M) (μ:M→ℝ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (p:M) (hp:IsLocalMax (fun q:M↦μ q 1) p) (q:M) :
    μ q 1≤μ p 1 :=
  actualOriginalCircle_local_max_global ψ Ω μ hμ (by simp) 1 one_ne_zero p hp q

end RawActualOriginalCircleSupportingMax
#print axioms CannasHarness.Chapter28ActualOriginalCircleSupportingMax.actualOriginalCircle_local_max_global
#print axioms RawActualOriginalCircleSupportingMax.raw_original_circle_support
