import CannasHarness.Chapter30ActualSaturatedSplitClockPushforward
import CannasHarness.Chapter30ActualCompactSliceTransporter
import CannasHarness.Chapter30ActualMomentWindowDeckLevel

/-! A genuine regular finite orbit window and a genuine split
at its fixed slice center give a full open G-saturated footprint.
The slice is the actual intersection of inverse H-translates;
its complete original inverse image is proved from the deck fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (H : Subgroup G) [MulAction H X]
  (μ : M→(D→L[ℝ]ℝ)) (x₀ : X)

structure ActualDeckInvariantSplitFootprint where
  split : PartialDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,Z) X Z ∞
  center_split : x₀∈split.source
  first_eq : ∀ x∈split.source,(split x).1=W.moment μ x
  sliceOpen : Opens X
  slice_eq : (sliceOpen:Set X)=⋂ k : H,(fun x : X=>k•x) ⁻¹' split.source
  center_slice : x₀∈sliceOpen
  slice_subset : (sliceOpen:Set X)⊆split.source
  slice_invariant : ∀ (k : H) x,k•x∈sliceOpen ↔ x∈sliceOpen
  footprint : Opens M
  footprint_eq : (footprint:Set M)=W.ambient '' ((univ:Set G) ×ˢ (sliceOpen:Set X))
  footprint_subset : (footprint:Set M)⊆W.image
  saturated : actualCoareaSaturatedOriginalSet (ψ:=ψ) footprint
  complete_preimage : W.ambient ⁻¹' (footprint:Set M)=(univ:Set G) ×ˢ (sliceOpen:Set X)

namespace ActualDeckInvariantSplitFootprint
variable {W H μ x₀} (P : ActualDeckInvariantSplitFootprint W H μ x₀)

theorem slice_preimage : actualCoareaSaturatedSlice W P.footprint=P.sliceOpen := by
  ext x
  have h := congrArg (fun S : Set (G×X)=>((1:G),x)∈S) P.complete_preimage
  change (W.ambient (1,x)∈(P.footprint:Set M))=((1:G)∈univ ∧ x∈(P.sliceOpen:Set X)) at h
  rw [W.ambient_unit] at h
  simpa only [actualCoareaSaturatedSlice,mem_preimage,mem_univ,true_and] using iff_of_eq h

theorem center_ambient : W.slice x₀∈P.footprint := by
  have h := P.center_slice
  change x₀∈(P.sliceOpen:Set X) at h
  rw [←P.slice_preimage] at h
  exact h

theorem subset_window_and_split (A : Set M) (hA : A⊆P.footprint) :
    A⊆W.image ∧ actualCoareaSaturatedSlice W A⊆P.split.source := by
  refine ⟨hA.trans P.footprint_subset,?_⟩
  intro x hx
  have h : x∈actualCoareaSaturatedSlice W P.footprint := hA hx
  rw [P.slice_preimage] at h
  exact P.slice_subset h

end ActualDeckInvariantSplitFootprint

variable [Finite H] [ContinuousConstSMul H X]

/-- The divisor's actual diagonal action is retained. In particular
no effectiveness of the slice action is needed to get an exact
entire inverse image of the smaller original open set. -/
def actual_deck_invariant_split_footprint (hCov : W.DeckCover H)
    (a : PartialDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,Z) X Z ∞)
    (hx : x₀∈a.source) (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
    (hFix : ∀ k : H,k•x₀=x₀) : ActualDeckInvariantSplitFootprint W H μ x₀ := by
  let S : Opens X := ⟨actualFiniteSliceCore (H:=H) a.source,
    actualFiniteSliceCore_isOpen _ a.open_source⟩
  have hInv (k : H) (x : X) : k•x∈S ↔ x∈S := actualFiniteSliceCore_invariant _ _ _
  let T := (univ:Set G) ×ˢ (S:Set X)
  let A : Opens M := ⟨W.ambient '' T,W.ambient_localDiff.isOpenMap _ (isOpen_univ.prod S.isOpen)⟩
  refine ⟨a,hx,hFirst,S,?_,actualFiniteSliceCore_fixed_mem _ x₀ hx hFix,
    actualFiniteSliceCore_subset _,hInv,A,rfl,?_,?_,?_⟩
  · ext x
    simp only [S,actualFiniteSliceCore,Opens.coe_mk,mem_setOf_eq,mem_iInter,mem_preimage]
  · rintro _ ⟨v,_,rfl⟩
    exact (W.projection v).property
  · intro g p hp
    obtain ⟨⟨b,x⟩,hz,rfl⟩ := hp
    refine ⟨(g*b,x),hz,?_⟩
    rw [W.ambient_apply,W.ambient_apply,ψ.mul]
  · letI t := actualDiagonalSliceAction (S:=X) H
    letI : SMul H (G×X) := t.toSMul
    ext v
    constructor
    · rintro ⟨z,hz,he⟩
      have hEq : W.projection v=W.projection z := Subtype.ext he.symm
      obtain ⟨k,hk⟩ := hCov.apply_eq_iff_mem_orbit.mp hEq
      have hk₂ : k•z.2=v.2 := congrArg (fun w : G×X=>w.2) hk
      exact ⟨mem_univ _,hk₂ ▸ (hInv k z.2).mpr hz.2⟩
    · intro hv
      exact ⟨v,hv,rfl⟩

#print axioms ActualDeckInvariantSplitFootprint.slice_preimage
#print axioms ActualDeckInvariantSplitFootprint.center_ambient
#print axioms ActualDeckInvariantSplitFootprint.subset_window_and_split
#print axioms actual_deck_invariant_split_footprint
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
