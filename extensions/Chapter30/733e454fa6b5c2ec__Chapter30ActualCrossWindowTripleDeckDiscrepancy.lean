import CannasHarness.Chapter30ActualCrossWindowTriplePhaseGerms
import CannasHarness.Chapter30ActualMomentWindowDeckLevel

/-! The third ambient translation need not be the product.
The actual discrepancy fixes the original target point and is
identified, by the true diagonal deck fibers, with an element
fixing the actual target slice representative. It is not
replaced by its effect on a quotient or by its derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas

section Label
variable {G : Type*} [Group G]

def actualCrossWindowTripleLabelDiscrepancy (g₁₂ g₂₃ g₁₃ : G) : G :=
  g₁₃*(g₂₃*g₁₂)⁻¹

theorem actual_cross_window_triple_discrepancy_mul (g₁₂ g₂₃ g₁₃ : G) :
    actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃*(g₂₃*g₁₂)=g₁₃ :=
  by unfold actualCrossWindowTripleLabelDiscrepancy; rw [mul_assoc,inv_mul_cancel,mul_one]

theorem actual_cross_window_triple_discrepancy_one_iff (g₁₂ g₂₃ g₁₃ : G) :
    actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃=1 ↔ g₁₃=g₂₃*g₁₂ := by
  constructor
  · intro h
    have e := actual_cross_window_triple_discrepancy_mul g₁₂ g₂₃ g₁₃
    rw [h,one_mul] at e
    exact e.symm
  · intro h
    unfold actualCrossWindowTripleLabelDiscrepancy
    rw [h,mul_inv_cancel]

variable {D E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

theorem actual_cross_window_triple_discrepancy_in_original_stabilizer
    (ψ : SmoothAction D G E M) (p₁ p₂ p₃ : M) (g₁₂ g₂₃ g₁₃ : G)
    (h₁₂ : ψ.action g₁₂ p₁=p₂) (h₂₃ : ψ.action g₂₃ p₂=p₃) (h₁₃ : ψ.action g₁₃ p₁=p₃) :
    actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃∈ψ.stabilizer p₃ := by
  let d := actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃
  change ψ.action d p₃=p₃
  calc
    ψ.action d p₃=ψ.action d (ψ.action g₂₃ (ψ.action g₁₂ p₁)) := by rw [h₁₂,h₂₃]
    _=ψ.action (d*(g₂₃*g₁₂)) p₁ := by rw [ψ.mul d (g₂₃*g₁₂),ψ.mul g₂₃ g₁₂]
    _=ψ.action g₁₃ p₁ := congrArg (fun a=>ψ.action a p₁)
      (actual_cross_window_triple_discrepancy_mul g₁₂ g₂₃ g₁₃)
    _=p₃ := h₁₃
end Label

section ActualDeck
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)

theorem ActualNativeMomentWindow.exists_original_deck_discrepancy
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X)
    (H : Subgroup G) [MulAction H X] (hC : W.DeckCover H)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD)
    (p₁ p₂ : M) (x : W.Level μ c) (g₁₂ g₂₃ g₁₃ : G)
    (h₁₂ : ψ.action g₁₂ p₁=p₂) (h₂₃ : ψ.action g₂₃ p₂=W.levelAnchor μ c x)
    (h₁₃ : ψ.action g₁₃ p₁=W.levelAnchor μ c x) :
    letI := W.deckLevelAction H μ hμ c hC
    ∃ d : H,(d:G)=actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃ ∧
      (d:G)∈ψ.stabilizer (W.levelAnchor μ c x) ∧ d•x=x ∧
      g₁₃=(d:G)*(g₂₃*g₁₂) ∧ ((d:G)=1 ↔ g₁₃=g₂₃*g₁₂) := by
  letI := W.deckLevelAction H μ hμ c hC
  let d := actualCrossWindowTripleLabelDiscrepancy g₁₂ g₂₃ g₁₃
  have hd : d∈ψ.stabilizer (W.levelAnchor μ c x) :=
    actual_cross_window_triple_discrepancy_in_original_stabilizer ψ p₁ p₂ (W.levelAnchor μ c x)
      g₁₂ g₂₃ g₁₃ h₁₂ h₂₃ h₁₃
  obtain ⟨a,ha,he⟩ := (W.deck_ambient_anchor_stabilizer H hC x.val d).mp hd
  refine ⟨a,he,he.symm ▸ hd,W.deck_level_fixed_of_slice_fixed H μ hμ c hC a x ha,?_,?_⟩
  · rw [he]
    exact (actual_cross_window_triple_discrepancy_mul g₁₂ g₂₃ g₁₃).symm
  · rw [he]
    exact actual_cross_window_triple_discrepancy_one_iff g₁₂ g₂₃ g₁₃
end ActualDeck

#print axioms actual_cross_window_triple_discrepancy_one_iff
#print axioms actual_cross_window_triple_discrepancy_in_original_stabilizer
#print axioms ActualNativeMomentWindow.exists_original_deck_discrepancy
end CannasHarness.Smooth.Ch30ActualCrossWindow
