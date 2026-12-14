import CannasHarness.Chapter18ActualCompactBandSmoothPeriodBranch

/-! Checked positive compact-family component, distinct from the
false interpretation of the book's single-start clause. Every
continued period refers to the literal original ordered clocks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawCorrectCompactFamilyPeriodBranch
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

theorem raw_actual_period_branch_of_compact_regular_band
    (H : ActualJointHamiltonianData n E M) (c : Y) (C : Opens Y) (hc : c ∈ C)
    (hComp : ∀ b ∈ C, CompactSpace (JointLevel (actualJointIntegralMap H.f) b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) (τ : Y)
    (hReturn : orderedNativeClocks H.clock τ p.val = p.val) :
    ∃ S : Opens Y, c∈S ∧ (S : Set Y) ⊆ C ∧
      ∃ σ : Y → M, ContMDiffOn IY IM ∞ σ (S : Set Y) ∧ σ c = p.val ∧
      ∃ ρ : Y → Y, ContMDiffOn IY IY ∞ ρ (S : Set Y) ∧ ρ c = τ ∧
        ∀ b ∈ S, actualJointIntegralMap H.f (σ b) = b ∧
          orderedNativeClocks H.clock (ρ b) (σ b) = σ b := by
  let f := actualJointIntegralMap H.f
  have hy : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hy,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) hreg hD
  letI := hComp c hc
  let hComplete := H.compact_whole_level_original_complete (c := c)
  have hReq : τ ∈ H.periodGroup hComplete p := by
    apply (H.mem_periodGroup hComplete p τ).mpr
    apply Subtype.ext
    exact (H.actualAmbientJointEndpoint_agrees_levelOrbit hComplete p τ).symm.trans hReturn
  obtain ⟨S,hcS,hSC,ρ,hρ,hρ₀,hBranch⟩ :=
    H.actual_compact_regular_period_branch_with_native_membership D p C hc hComp hdim hreg hComplete τ hReq
  let V := D.actualNearbyLevelSectionDomain p
  let S' : Opens Y := S ⊓ V
  have hcS' : c∈S' := ⟨hcS,(D.actualNearbyLevelSection_at_center p).1⟩
  let σ := D.actualNearbyLevelSection p
  have hs := D.actualNearbyLevelSection_smooth_section p
  refine ⟨S',hcS',fun _ hb => hSC hb.1,σ,hs.1.mono (fun _ hb => hb.2),
    (D.actualNearbyLevelSection_at_center p).2,ρ,hρ.mono (fun _ hb => hb.1),hρ₀,?_⟩
  intro b hb
  obtain ⟨q,hcb,hq,hper⟩ := hBranch b hb.1
  refine ⟨hs.2 _ hb.2,?_⟩
  change H.actualAmbientJointEndpoint (ρ b) (σ b) = σ b
  have hhq : q.val = σ b := hq
  calc
    H.actualAmbientJointEndpoint (ρ b) (σ b) = H.actualAmbientJointEndpoint (ρ b) q.val :=
      congrArg (H.actualAmbientJointEndpoint (ρ b)) hhq.symm
    _ = (H.flowOrbit hcb q (ρ b)).val := H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q (ρ b)
    _ = q.val := congrArg Subtype.val ((H.mem_periodGroup hcb q (ρ b)).mp hper)
    _ = σ b := hhq

#print axioms raw_actual_period_branch_of_compact_regular_band
end RawCorrectCompactFamilyPeriodBranch
