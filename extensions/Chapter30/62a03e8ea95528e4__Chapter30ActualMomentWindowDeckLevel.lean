import CannasHarness.Chapter30ActualMomentWindowCanonicalLevel
import CannasHarness.Chapter30ActualPhaseAnchorStabilizer
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm

/-! Explicitly keep each original finite diagonal deck action
under the literal regular level. The ambient inclusion and the
fixed representative are reconstructed from its actual fibers.
The target sheet's injectivity is supplied by the original
native local diffeomorphism, not an injective orbit projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30FiniteStabilizerChart Ch30ActualLiteralAmbientIsotropy
open Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction

section Window
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)
  (H : Subgroup G) [MulAction H X]

def ActualNativeMomentWindow.DeckCover : Prop :=
  letI d := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := d.toSMul
  IsQuotientCoveringMap W.projection H

theorem ActualNativeMomentWindow.deck_ambient_anchor_stabilizer (hC : W.DeckCover H) (x : X) (g : G) :
    g∈ψ.stabilizer (W.slice x) ↔ ∃ a : H,a•x=x ∧ (a:G)=g := by
  letI := actualBookRegularAction ψ
  letI d := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := d.toSMul
  have hA (b : G) (p : G×X) : W.ambient (b*p.1,p.2)=b•W.ambient p :=
    (W.ambient_apply (b*p.1,p.2)).trans
      ((ψ.mul b p.1 (W.slice p.2)).trans (congrArg (ψ.action b) (W.ambient_apply p).symm))
  have hDeck (p t : G×X) : W.ambient p=W.ambient t ↔ p∈MulAction.orbit H t :=
    ⟨fun e=>hC.apply_eq_iff_mem_orbit.mp (Subtype.ext e),
      fun e=>congrArg (Subtype.val : W.image→M) (hC.apply_eq_iff_mem_orbit.mpr e)⟩
  have h := actual_phase_anchor_stabilizer_mem_iff H W.ambient hA hDeck x g
  rwa [W.ambient_unit x] at h

theorem ActualNativeMomentWindow.deck_anchor_equivariant (hC : W.DeckCover H) (a : H) (x : X) :
    W.slice (a•x)=ψ.action (a:G) (W.slice x) := by
  letI d := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := d.toSMul
  let p : G×X := ((a:G),x)
  have he : a•p=((1:G),a•x) := by
    change ((a:G)*(a:G)⁻¹,a•x)=((1:G),a•x)
    rw [mul_inv_cancel]
  calc
    W.slice (a•x)=W.ambient (1,a•x) := (W.ambient_unit (a•x)).symm
    _=W.ambient (a•p) := congrArg W.ambient he.symm
    _=W.ambient p := congrArg (Subtype.val : W.image→M) (hC.map_smul a (e:=p))
    _=ψ.action (a:G) (W.slice x) := W.ambient_apply p
theorem ActualNativeMomentWindow.ambient_stabilizer_le_deck (hC : W.DeckCover H) (x : X) :
    ψ.stabilizer (W.slice x)≤H := by
  intro k hk
  obtain ⟨a,_,rfl⟩ := (W.deck_ambient_anchor_stabilizer H hC x k).mp hk
  exact a.property

theorem ActualNativeMomentWindow.deck_inclusion_fixed (hC : W.DeckCover H) (x : X)
    (K : Subgroup G) (hInc : K≤H) (hFix : K≤ψ.stabilizer (W.slice x)) (k : K) :
    (Subgroup.inclusion hInc k)•x=x := by
  obtain ⟨a,ha,he⟩ := (W.deck_ambient_anchor_stabilizer H hC x k.val).mp (hFix k.property)
  have hk : Subgroup.inclusion hInc k=a := Subtype.ext he.symm
  rw [hk]
  exact ha

end Window

section Level
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)

omit [IsManifold 𝓘(ℝ,ES) ∞ M] in
theorem ActualNativeMomentWindow.levelProductAnchor_locally_inj
    (μ : M→TD) (c : TD) (v : W.Level μ c) :
    ∃ U : Opens (G×W.Level μ c),((1:G),v)∈U ∧ InjOn (W.levelProductAnchor μ c) (U:Set (G×W.Level μ c)) := by
  obtain ⟨P,hP,hEq⟩ := W.ambient_localDiff ((1:G),v.val)
  let j : G×W.Level μ c→G×X := fun p=>(p.1,p.2.val)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let U : Opens (G×W.Level μ c) := ⟨j⁻¹'P.source,P.open_source.preimage hj⟩
  refine ⟨U,hP,fun y hy z hz he=>?_⟩
  have hY : j y∈P.source := hy
  have hZ : j z∈P.source := hz
  have hA (p : G×W.Level μ c) : W.ambient (j p)=W.levelProductAnchor μ c p :=
    W.ambient_apply (j p)
  have h : P (j y)=P (j z) :=
    (hEq hY).symm.trans ((hA y).trans (he.trans ((hA z).symm.trans (hEq hZ))))
  have hJ := P.toPartialEquiv.injOn hY hZ h
  exact Prod.ext (congrArg (fun t : G×X=>t.1) hJ) (Subtype.ext (congrArg (fun t : G×X=>t.2) hJ))

namespace ActualNativeMomentWindow
variable (H : Subgroup G) [MulAction H X]
  {w : SymplecticForm (RealCoordinates (2*n)) M} (μ : M→(D→L[ℝ]ℝ))
  (hμ : IsMomentMap ψ w μ) (c : D→L[ℝ]ℝ)
  (hC : W.DeckCover H)

include w hμ hC in
theorem deck_moment_invariant (a : H) (x : X) : W.moment μ (a•x)=W.moment μ x :=
  (congrArg μ (W.deck_anchor_equivariant H hC a x)).trans
    (actual_original_phase_moment_action_invariant ψ w μ hμ (a:G) (W.slice x))

@[reducible]
def deckLevelAction : MulAction H (W.Level μ c) :=
  actualNativeFixedLevelMulAction (W.moment μ) c (W.deck_moment_invariant H μ hμ hC)

include hC in
theorem deck_level_anchor_equivariant (a : H) (x : W.Level μ c) :
    letI := W.deckLevelAction H μ hμ c hC
    W.levelAnchor μ c (a•x)=ψ.action (a:G) (W.levelAnchor μ c x) :=
  W.deck_anchor_equivariant H hC a x.val

theorem deck_level_fixed_of_slice_fixed (a : H) (x : W.Level μ c) (h : a•x.val=x.val) :
    letI := W.deckLevelAction H μ hμ c hC
    a•x=x :=
  Subtype.ext h

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]

include hC in
theorem deckLevel_smooth
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (hS : ∀ a : H,ContMDiff IB IB ∞ (fun x : X=>a•x)) :
    letI := W.levelChart μ c hμ hmul
    letI := W.deckLevelAction H μ hμ c hC
    ∀ a : H,ContMDiff IK IK ∞ (fun x : W.Level μ c=>a•x) := by
  let h := W.moment_submersion μ hμ hmul
  let hR (x : W.Level μ c) := h.2 x.val
  let hDim := actual_native_fixed_level_standard_finrank (W.moment μ) c hR
  exact fun a=>actual_native_fixed_level_action_smooth (W.moment μ) h.1 c hR hDim
    (W.deck_moment_invariant H μ hμ hC) hS a

end ActualNativeMomentWindow
end Level
#print axioms ActualNativeMomentWindow.deck_ambient_anchor_stabilizer
#print axioms ActualNativeMomentWindow.deck_anchor_equivariant
#print axioms ActualNativeMomentWindow.levelProductAnchor_locally_inj
#print axioms ActualNativeMomentWindow.deckLevel_smooth
end CannasHarness.Smooth.Ch30ActualCrossWindow
