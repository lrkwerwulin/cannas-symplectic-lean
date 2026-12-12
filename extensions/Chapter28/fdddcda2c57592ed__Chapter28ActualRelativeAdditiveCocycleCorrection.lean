import CannasHarness.Chapter28ActualFiniteMomentPatchWeights

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
variable {E W I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]

/-- Values away from the true double overlap are irrelevant to this
weighted correction because the topological weight support is
strictly inside the supplying chart. -/
def actualRelativePatchCorrection {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (c : I→I→E→W) (i : I) (x : E) : W :=
  ∑ k,ρ.weight k x • c k i x

theorem actualRelativeWeightedTerm_smooth {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (hU : ∀i,IsOpen (U i))
    (c : I→I→E→W) (hc : ∀ i j,ContDiffOn ℝ ∞ (c i j) ((S∩U i)∩U j))
    (k i : I) :
    ContDiffOn ℝ ∞ (fun x=>ρ.weight k x • c k i x) (S∩U i) := by
  intro x hx
  by_cases hSupp : x∈tsupport (ρ.weight k)
  · have hxk : x∈U k := ρ.subordinate k hSupp
    have hK : U k∈𝓝[S∩U i] x := mem_nhdsWithin_of_mem_nhds ((hU k).mem_nhds hxk)
    have hRel : (S∩U k)∩U i∈𝓝[S∩U i] x := by
      filter_upwards [self_mem_nhdsWithin,hK] with y hy hky
      exact ⟨⟨hy.1,hky⟩,hy.2⟩
    have hci := (hc k i x ⟨⟨hx.1,hxk⟩,hx.2⟩).mono_of_mem_nhdsWithin hRel
    exact ((ρ.smooth k).contDiffWithinAt).smul hci
  · have hN : (tsupport (ρ.weight k))ᶜ∈𝓝[S∩U i] x :=
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hSupp)
    have hEq : (fun y=>ρ.weight k y • c k i y) =ᶠ[𝓝[S∩U i] x] (fun _=>0) := by
      filter_upwards [hN] with y hy
      rw [ρ.eq_zero_off_tsupport k hy,zero_smul]
    have h0 : ContDiffWithinAt ℝ ∞ (fun _ : E=>(0:W)) (S∩U i) x :=
      contDiff_const.contDiffWithinAt
    exact h0.congr_of_eventuallyEq hEq
      (by rw [ρ.eq_zero_off_tsupport k hSupp,zero_smul])

theorem actualRelativePatchCorrection_smooth {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (hU : ∀i,IsOpen (U i))
    (c : I→I→E→W) (hc : ∀ i j,ContDiffOn ℝ ∞ (c i j) ((S∩U i)∩U j))
    (i : I) : ContDiffOn ℝ ∞ (actualRelativePatchCorrection ρ c i) (S∩U i) := by
  apply ContDiffOn.sum
  intro k _hk
  exact actualRelativeWeightedTerm_smooth ρ hU c hc k i

/-- The actual within-smooth correction has prescribed Čech differences
for any honest REAL additive cocycle. The cocycle is required only on
genuine triple intersections and the equality is on double overlaps. -/
theorem actualRelativePatchCorrection_difference {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (c : I→I→E→W)
    (hC : ∀ k i j x, x∈S → x∈U k → x∈U i → x∈U j → c k i x+c i j x=c k j x)
    (i j : I) (x : E) (hx : x∈(S∩U i)∩U j) :
    actualRelativePatchCorrection ρ c j x-actualRelativePatchCorrection ρ c i x=c i j x := by
  unfold actualRelativePatchCorrection
  rw [←Finset.sum_sub_distrib]
  calc
    (∑ k, (ρ.weight k x • c k j x-ρ.weight k x • c k i x)) =
        ∑ k,ρ.weight k x • c i j x := by
      apply Finset.sum_congr rfl
      intro k _hk
      by_cases h : x∈U k
      · rw [←smul_sub,←hC k i j x hx.1.1 h hx.1.2 hx.2,add_comm (c k i x),add_sub_cancel_right]
      · rw [ρ.eq_zero_off_patch k h,zero_smul,zero_smul,zero_smul,sub_zero]
    _ = c i j x := by rw [←Finset.sum_smul,ρ.one_on x hx.1.1,one_smul]

/-- Native relative real coboundary from only a closed moment base and
its actual finite ambient open cover. No partition, extension through a
corner, or matching smooth representatives is given as input. -/
theorem exists_actual_relative_additive_coboundary [FiniteDimensional ℝ E]
    (S : Set E) (hS : IsClosed S) (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (hCover : S⊆⋃ i,U i) (c : I→I→E→W) (hc : ∀ i j,ContDiffOn ℝ ∞ (c i j) ((S∩U i)∩U j))
    (hC : ∀ k i j x, x∈S → x∈U k → x∈U i → x∈U j → c k i x+c i j x=c k j x) :
    ∃ a : I→E→W, (∀ i, ContDiffOn ℝ ∞ (a i) (S∩U i)) ∧
      ∀ i j x, x∈(S∩U i)∩U j → a j x-a i x=c i j x := by
  obtain ⟨ρ⟩ := exists_actual_finite_moment_patch_weights S hS U hU hCover
  exact ⟨actualRelativePatchCorrection ρ c,
    actualRelativePatchCorrection_smooth ρ hU c hc,actualRelativePatchCorrection_difference ρ c hC⟩

end CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
