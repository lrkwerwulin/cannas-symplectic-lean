import CannasHarness.Chapter30ActualCrossWindowInvariantQuotient
import CannasHarness.Chapter30ActualOriginalMomentLevelAnchorQuotient
import CannasHarness.Chapter30ActualOriginalCrossWindowStabilizerEquivariance
import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood

/-! On an actual separated slice patch, the original global
orbit-identification reduces to the exact common original
ambient stabilizer, acting by its actual inclusion into the
original diagonal deck group. Subgroups acting trivially are
kept; the quotient uses the literal action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30ActualLiteralSliceIsotropy

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  {η : SymplecticForm (RealCoordinates (2*n)) M}
local notation "TD" => (D→L[ℝ]ℝ)

namespace ActualNativeMomentWindow
variable (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)

theorem originalOrbitAnchor_common_stabilizer_open_chart
    (H : Subgroup G) [MulAction H X] (hC : W.DeckCover H)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) (u : W.Level μ c)
    (K : Subgroup G) (hInc : K≤H) (hK : K=ψ.stabilizer (W.levelAnchor μ c u))
    (V : Opens (W.Level μ c))
    (hSep : letI := W.deckLevelAction H μ hμ c hC
      ∀ a : H,a∉MulAction.stabilizer H u →
        Disjoint ((fun z : W.Level μ c=>a•z) '' (V:Set (W.Level μ c))) (V:Set (W.Level μ c)))
    (hV : letI := W.commonDeckLevelAction H μ hμ c hC K hInc
      ∀ (k : K) (z : W.Level μ c),k•z∈V ↔ z∈V) :
    letI := W.commonDeckLevelAction H μ hμ c hC K hInc
    letI := actualCrossWindowInvariantOpenAction V hV
    Nonempty (ActualLiteralOpenOrbitQuotientChart K
      (W.originalOrbitAnchor μ hμ c∘(Subtype.val : V→W.Level μ c))) := by
  letI := W.deckLevelAction H μ hμ c hC
  letI := W.commonDeckLevelAction H μ hμ c hC K hInc
  letI := actualCrossWindowInvariantOpenAction V hV
  let f := W.originalOrbitAnchor μ hμ c∘(Subtype.val : V→W.Level μ c)
  have hA := W.originalOrbitAnchor_continuous_open μ hμ c
  have hOp : IsOpenMap f := hA.2.comp V.isOpen.isOpenMap_subtype_val
  have hf : Continuous f := hA.1.comp continuous_subtype_val
  refine exists_actual_literal_open_orbit_quotient_chart f hOp hf (fun x y=>?_ )
  have hH := W.originalOrbitAnchor_fibers_are_deck_orbits H hC μ hμ c x.val y.val
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hH.mp h
    have haFix : a∈MulAction.stabilizer H u := by
      by_contra hNo
      exact Set.disjoint_left.mp (hSep a hNo) ⟨y.val,y.property,ha⟩ x.property
    have haK : (a:G)∈K := by
      rw [hK]
      change ψ.action (a:G) (W.levelAnchor μ c u)=W.levelAnchor μ c u
      exact (W.deck_level_anchor_equivariant H μ hμ c hC a u).symm.trans
        (congrArg (W.levelAnchor μ c) (MulAction.mem_stabilizer_iff.mp haFix))
    let k : K := ⟨a.val,haK⟩
    have hk : Subgroup.inclusion hInc k=a := Subtype.ext rfl
    refine ⟨k,Subtype.ext ?_⟩
    change (Subgroup.inclusion hInc k)•y.val=x.val
    rwa [hk]
  · rintro ⟨k,h⟩
    have hk : (Subgroup.inclusion hInc k)•y.val=x.val := congrArg Subtype.val h
    exact hH.mpr ⟨Subgroup.inclusion hInc k,hk⟩

end ActualNativeMomentWindow
#print axioms ActualNativeMomentWindow.originalOrbitAnchor_common_stabilizer_open_chart
end CannasHarness.Smooth.Ch30ActualCrossWindow
