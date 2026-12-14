import CannasHarness.Chapter18ActualCompactLiouvilleBranchWindow

/-! This client has only the original tori hypothesis for the one
selected central leaf. It provides no properness, no compactness of
the whole level or other fibers, and no supplied regular window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawActualLocalCompactLiouvilleBranch

open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)

theorem raw_original_one_compact_regular_leaf_has_true_compact_window
    (H : ActualJointHamiltonianData n E M) (c : Y)
    (p : JointLevel (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ q : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hK : IsCompact (connectedComponent p)) :
    ∃ ε > (0:ℝ), ∃ W : Opens M,
      p.val∈W ∧ (W : Set M)⊆(actualJointIntegralMap H.f) ⁻¹' Metric.ball c ε ∧
      (W : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y) =
        (Subtype.val : JointLevel (actualJointIntegralMap H.f) c→M) '' connectedComponent p ∧
      (∀ x∈W, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) x)) ∧
      (∀ L⊆Metric.ball c ε, IsCompact L → IsCompact ((W : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' L)) ∧
      ∀ b∈Metric.ball c ε, CompactSpace (JointLevel (actualJointIntegralMap H.f ∘ (Subtype.val : W→M)) b) := by
  let f := actualJointIntegralMap H.f
  have hf := (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)).continuous
  obtain ⟨O,_,hR,ε,hε,_,hKsub,hCent,hPr,hFib⟩ :=
    H.actualCompactLiouvilleLeaf_isolatedRegularWindow p hdim hReg hK
  let W : Opens M := ⟨(O : Set M) ∩ f ⁻¹' Metric.ball c ε,
    O.isOpen.inter (Metric.isOpen_ball.preimage hf)⟩
  exact ⟨ε,hε,W,hKsub ⟨p,mem_connectedComponent,rfl⟩,fun _ hx => hx.2,hCent,
    (fun x hx => hR (subset_closure hx.1)),hPr,hFib⟩

#print axioms raw_original_one_compact_regular_leaf_has_true_compact_window
end RawActualLocalCompactLiouvilleBranch
