import CannasHarness.Chapter28ActualFiniteMomentPatchWeights
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualFiniteRelativePhaseSampling
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
variable {E I K : Type} [NormedAddCommGroup E] [Fintype K]

/-- A genuine finite refinement of the original compact relative
cover: in its chosen original marking the actual continuous phase
oscillates by less than ε, simultaneously in ALL torus coordinates. -/
theorem exists_finite_actual_relative_phase_sampling (S : Set E) (hS : IsCompact S)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃i,U i)
    (σ : I→E→K→Circle) (hσ : ∀i,ContinuousOn (σ i) (S∩U i))
    (ε : ℝ) (hε : 0<ε) :
    ∃ (T : Finset S) (mark : S→I) (W : S→Set E),
      (∀a,IsOpen (W a)) ∧ (∀a,(a:E)∈W a) ∧ (∀a,W a⊆U (mark a)) ∧
      (S⊆⋃ a : ↥T,W a.val) ∧
      ∀ a : S,∀ q∈S∩W a,∀ k,‖(σ (mark a) q k:ℂ)-(σ (mark a) a.val k:ℂ)‖<ε := by
  have hA (a:S) : ∃ i, a.val∈U i := mem_iUnion.mp (hCover a.property)
  choose mark hMark using hA
  have hW (a:S) : ∃ W:Set E,IsOpen W ∧ a.val∈W ∧ W⊆U (mark a) ∧
      ∀ q∈S∩W,∀ k,‖(σ (mark a) q k:ℂ)-(σ (mark a) a.val k:ℂ)‖<ε := by
    let f (q:E) (k:K) : ℂ := σ (mark a) q k
    have hf : ContinuousOn f (S∩U (mark a)) := by
      apply continuousOn_pi.mpr
      intro k
      exact continuous_subtype_val.comp_continuousOn ((continuous_apply k).comp_continuousOn (hσ _))
    have hB : f ⁻¹' ball (f a.val) ε∈𝓝[S∩U (mark a)] a.val :=
      (hf a.val ⟨a.property,hMark a⟩).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hε)
    rw [nhdsWithin,Filter.mem_inf_principal] at hB
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨ball a.val δ∩U (mark a),isOpen_ball.inter (hU _),
      ⟨mem_ball_self hδ,hMark a⟩,inter_subset_right,?_⟩
    intro q hq k
    have hfB : dist (f q) (f a.val)<ε := hSub hq.2.1 ⟨hq.1,hq.2.2⟩
    rw [dist_eq_norm] at hfB
    exact (norm_le_pi_norm (f q-f a.val) k).trans_lt hfB
  choose W hO hC hSub hOsc using hW
  have hAll : S⊆⋃a:S,W a := by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hC ⟨q,hq⟩⟩
  obtain ⟨T,hT⟩ := hS.elim_finite_subcover W hO hAll
  refine ⟨T,mark,W,hO,hC,hSub,?_,hOsc⟩
  intro q hq
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hT hq)
  obtain ⟨haT,haW⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,haT⟩,haW⟩

end CannasHarness.Chapter28ActualFiniteRelativePhaseSampling
