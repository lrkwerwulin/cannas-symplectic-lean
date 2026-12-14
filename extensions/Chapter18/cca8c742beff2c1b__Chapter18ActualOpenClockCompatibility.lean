import CannasHarness.Chapter18ActualOpenHamiltonianRestriction
import CannasHarness.Chapter18ActualCompactBandJointEndpoint

/-! Compactness solely on the restricted genuine joint level gives
whole-real trajectories of the original ambient vector fields at every
point of that level. The clocks agree in both directions of time by
native maximal uniqueness; an independent new flow is not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n→ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable (W : Opens M) (x₀ : W)
local notation "Hₒ" => H.actualOpenRestriction W x₀

/-- Actual original maximal clocks coincide with the projected
restricted clocks on the entire real line, even if the original
Hamiltonian fields are incomplete away from the chosen window. -/
theorem actualOpenRestriction_clocks_agree_at_complete_level {b : Y}
    (hB : (Hₒ).CompleteOnLevel b) (i : Fin n) (p : (Hₒ).level b) :
    H.domain i p.val.val=univ ∧
      ∀ t : ℝ, ((Hₒ).clock i t p.val).val=H.clock i t p.val.val := by
  let γ : ℝ→M := (Subtype.val : W→M) ∘ (fun t => (Hₒ).clock i t p.val)
  have hγ : ActualTimeSolutionOn (H.stationary i) univ γ := by
    intro t _
    have h1 := (Hₒ).clock_ode i p.val ((Hₒ).clock_complete hB i p ▸ mem_univ t)
    have h2 : MDifferentiableAt IM IM (Subtype.val : W→M) ((Hₒ).clock i t p.val) :=
      contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
    have h3 := h2.hasMFDerivAt.comp t h1
    let L : E→L[ℝ]E := mfderiv IM IM (Subtype.val : W→M) ((Hₒ).clock i t p.val)
    change HasMFDerivAt IR IM γ t (L.comp (timeLine (D:=E)
      ((H.field i).atPoint (γ t)))) at h3
    have hL : L=ContinuousLinearMap.id ℝ E :=
      actualOpenInclusion_mfderiv_identity W ((Hₒ).clock i t p.val)
    rw [hL,ContinuousLinearMap.id_comp] at h3
    exact h3
  have h0 : γ 0=p.val.val := congrArg (Subtype.val : W→M) ((Hₒ).clock_zero i p.val)
  have hE := actualMaximalTimeEval_extends (H.stationary_smooth i)
    isOpen_univ ordConnected_univ (mem_univ (0:ℝ)) γ hγ h0
  exact ⟨Subset.antisymm (subset_univ _) hE.1,fun t => (hE.2 (mem_univ t)).symm⟩

theorem actualOpenRestriction_compact_level_clocks_agree {b : Y}
    [CompactSpace ((Hₒ).level b)] (i : Fin n) (p : (Hₒ).level b) :
    H.domain i p.val.val=univ ∧
      ∀ t : ℝ, ((Hₒ).clock i t p.val).val=H.clock i t p.val.val :=
  H.actualOpenRestriction_clocks_agree_at_complete_level W x₀ (Hₒ).compact_whole_level_original_complete i p

/-- Same ordered endpoint for all times, with the original ambient
clock on the right, not a second integrable system. -/
theorem actualOpenRestriction_jointEndpoint_agrees {b : Y}
    (hB : (Hₒ).CompleteOnLevel b) (p : (Hₒ).level b) (t : Y) :
    ((Hₒ).actualAmbientJointEndpoint t p.val).val=H.actualAmbientJointEndpoint t p.val.val := by
  have h1 := orderedNativeClocks_intertwines ((Hₒ).clockOnLevel hB) H.clock
    (fun q : (Hₒ).level b => q.val.val)
    (fun i s q => (H.actualOpenRestriction_clocks_agree_at_complete_level W x₀ hB i q).2 s)
    t p
  rw [(Hₒ).actualAmbientJointEndpoint_agrees_levelOrbit hB]
  exact h1

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualOpenRestriction_clocks_agree_at_complete_level
#print axioms ActualJointHamiltonianData.actualOpenRestriction_compact_level_clocks_agree
#print axioms ActualJointHamiltonianData.actualOpenRestriction_jointEndpoint_agrees
end CannasHarness.Smooth.Ch18JointRegular
