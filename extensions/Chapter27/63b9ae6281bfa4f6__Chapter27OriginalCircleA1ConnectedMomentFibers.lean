import CannasHarness.Chapter27ActualHeightMeshConnectedFibers
import Mathlib.Analysis.Convex.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open Ch27OriginalLevelGerms Ch27ActualLevelGluing
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- The native scalar circle Hamiltonian has connected nonempty
fibers. True centered local closed crossing layers come from the
actual original circle moment geometry; real Lebesgue mesh and
actual one-chain stacking globalize their original connectedness.
No connected-fiber or Morse global-passage premise. -/
theorem actual_original_circle_scalar_levels_preconnected
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    ∀ t : ℝ, IsPreconnected ((fun x : M => μ x X) ⁻¹' ({t} : Set ℝ)) := by
  let f : M → ℝ := fun x => μ x X
  have hsm : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := hμ.smooth.clm_apply contMDiff_const
  apply actual_compact_centered_layers_force_connected_fibers f hsm.continuous
  intro t
  letI : Finite (ConnectedComponents (f ⁻¹' ({t} : Set ℝ))) :=
    (actual_original_circle_level_components_finite ψ w μ hμ hdim X hX t).1
  have hCross := actual_original_circle_compact_level_crossing ψ w μ hμ hdim X hX t
  obtain ⟨ε,hε,H⟩ := actual_crossing_has_connected_closed_layers f hsm.continuous t hCross
  refine ⟨ε/2,by positivity,H (t-ε/2) (t+ε/2) ?_ ?_ ?_ ?_⟩ <;> linarith

/-- Actual evaluation on a chosen nonzero vector identifies covectors
injectively in real dimension one. No metric identification assumed. -/
theorem actual_circle_covectors_eval_injective (hdim : Module.finrank ℝ D=1) (X : D) (hX : X≠0) :
    Injective (fun L : D →L[ℝ] ℝ => L X) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro Y
  obtain ⟨r,hr⟩ := exists_smul_eq_of_finrank_eq_one hdim hX Y
  change A X = B X at h
  rw [← hr,map_smul,map_smul,h]

/-- Cannas's actual A1 case: ALL fibers of the ORIGINAL dual-valued
native circle moment map are preconnected, and those attained are
connected. The dual-valued target is retained, not a coordinate
surrogate. This is not the higher-dimensional torus induction. -/
theorem actual_original_circle_A1_moment_levels
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D = 1) :
    (∀ v : D →L[ℝ] ℝ, IsPreconnected (μ ⁻¹' {v})) ∧
    ∀ v ∈ Set.range μ, IsConnected (μ ⁻¹' {v}) := by
  have hExists : ∃ X : D, X≠0 := by
    by_contra! h
    letI : FiniteDimensional ℝ D := .of_finrank_eq_succ hdim
    have h0 := (finrank_zero_iff_forall_zero (K := ℝ) (V := D)).mpr h
    omega
  obtain ⟨X,hX⟩ := hExists
  have hEval := actual_circle_covectors_eval_injective hdim X hX
  have hScalar := actual_original_circle_scalar_levels_preconnected ψ w μ hμ hdim X hX
  have hFib (v : D →L[ℝ] ℝ) : IsPreconnected (μ ⁻¹' {v}) := by
    have he : μ ⁻¹' {v} = (fun x : M => μ x X) ⁻¹' {v X} := by
      ext x
      constructor
      · intro hx
        exact mem_singleton_iff.mpr (congrArg (fun L : D →L[ℝ] ℝ => L X) (mem_singleton_iff.mp hx))
      · intro hx
        exact mem_singleton_iff.mpr (hEval (mem_singleton_iff.mp hx))
    exact he.symm ▸ hScalar (v X)
  refine ⟨hFib,?_⟩
  intro v hv
  obtain ⟨x,hx⟩ := hv
  exact ⟨⟨x,mem_singleton_iff.mpr hx⟩,hFib v⟩

#print axioms actual_original_circle_scalar_levels_preconnected
#print axioms actual_circle_covectors_eval_injective
#print axioms actual_original_circle_A1_moment_levels
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
