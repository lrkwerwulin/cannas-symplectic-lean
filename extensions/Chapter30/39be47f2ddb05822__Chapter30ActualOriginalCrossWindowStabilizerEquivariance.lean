import CannasHarness.Chapter30ActualCrossWindowJetConjugacy
import CannasHarness.Chapter30ActualMomentWindowDeckLevel
import CannasHarness.Chapter30ActualCrossWindowOriginalOrbitClass

/-! The common group really is the full original ambient point
stabilizer, acting by restriction of the two actual diagonal deck
actions. At an equal original orbit class, the smooth symplectic
branch has a finite-invariant open restriction with genuine
equivariance and equality of derivative kernels. No quotient by
ineffective elements, or global orbifold atlas, is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4350000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualNativeOrbitWindow

section CommonAction
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)

@[reducible]
def ActualNativeMomentWindow.commonDeckLevelAction
    {ψ : SmoothAction D G ES M} {w : SymplecticForm ES M}
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X) (H : Subgroup G) [MulAction H X]
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (c : TD) (hC : W.DeckCover H)
    (S : Subgroup G) (hInc : S≤H) : MulAction S (W.Level μ c) :=
  letI := W.deckLevelAction H μ hμ c hC
  MulAction.compHom (W.Level μ c) (Subgroup.inclusion hInc)
end CommonAction

section Original
variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem exists_actual_original_cross_window_common_stabilizer_overlap
    {ψ : SmoothAction D G ES M} {w : SymplecticForm ES M} (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (H₁ H₂ : Subgroup G) [Finite H₁] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : W₁.DeckCover H₁) (hC₂ : W₂.DeckCover H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c)
    (hClass : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨W₁.levelAnchor μ c u,u.property⟩ =
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨W₂.levelAnchor μ c v,v.property⟩) :
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    Finite K ∧ ψ.stabilizer (W₂.levelAnchor μ c v)=K ∧
    ∃ (h₁ : K≤H₁) (h₂ : K≤H₂),
      letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
      letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
      ∃ (hs₁ : ∀ k : K,ContMDiff IK₁ IK₁ ∞ (fun x : W₁.Level μ c=>k•x))
        (hs₂ : ∀ k : K,ContMDiff IK₂ IK₂ ∞ (fun x : W₂.Level μ c=>k•x))
        (hu : ∀ k : K,k•u=u) (hv : ∀ k : K,k•v=v)
        (g : G) (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
            ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v),
        IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift ∧
        Form.pullback (E:=K₁S) A.lift (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) w.form) =
          Form.pullback (E:=K₁S) (Subtype.val : A.domain→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) w.form) ∧
        (∀ z : A.domain,actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨W₁.levelAnchor μ c z.val,z.val.property⟩ =
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨W₂.levelAnchor μ c (A.lift z),(A.lift z).property⟩) ∧
        Nonempty (ActualCrossWindowFiniteInvariantLift (H:=K) A) ∧
        ∃ J : K₁S≃L[ℝ]K₂S,
          (J : K₁S→L[ℝ]K₂S).comp
              (mfderiv IK₁ IK₁ (Subtype.val : A.domain→W₁.Level μ c) ⟨u,A.center_mem⟩) =
            mfderiv IK₁ IK₂ A.lift ⟨u,A.center_mem⟩ ∧
          (∀ (k : K) (x : K₁S),J (actualCrossWindowPointJet (V:=K₁S) u k x)=
              actualCrossWindowPointJet (V:=K₂S) v k (J x)) ∧
          actualCrossWindowPointJetKernel u hs₁ hu=actualCrossWindowPointJetKernel v hs₂ hv := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  obtain ⟨g,A,hA,hβ,hP⟩ :=
    exists_actual_cross_window_same_original_orbit_class_symplectic_overlap hω μ hμ hmul W₁ W₂ c u v hClass
  have he : ψ.stabilizer (W₂.levelAnchor μ c v)=K := by
    have h := (hP ⟨u,A.center_mem⟩).1
    rwa [A.lift_center] at h
  have h₁ : K≤H₁ := W₁.ambient_stabilizer_le_deck H₁ hC₁ u.val
  have h₂ : K≤H₂ := by
    rw [←he]
    exact W₂.ambient_stabilizer_le_deck H₂ hC₂ v.val
  letI : Finite K := Finite.of_injective (Subgroup.inclusion h₁) (Subgroup.inclusion_injective h₁)
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  have hsm₁ (k : K) : ContMDiff IK₁ IK₁ ∞ (fun x : W₁.Level μ c=>k•x) :=
    W₁.deckLevel_smooth H₁ μ hμ c hC₁ hmul hS₁ (Subgroup.inclusion h₁ k)
  have hsm₂ (k : K) : ContMDiff IK₂ IK₂ ∞ (fun x : W₂.Level μ c=>k•x) :=
    W₂.deckLevel_smooth H₂ μ hμ c hC₂ hmul hS₂ (Subgroup.inclusion h₂ k)
  have hu (k : K) : k•u=u :=
    W₁.deck_level_fixed_of_slice_fixed H₁ μ hμ c hC₁ (Subgroup.inclusion h₁ k) u
      (W₁.deck_inclusion_fixed H₁ hC₁ u.val K h₁ le_rfl k)
  have hv (k : K) : k•v=v := by
    have hs : K≤ψ.stabilizer (W₂.slice v.val) := by rw [show ψ.stabilizer (W₂.slice v.val)=K from he]
    exact W₂.deck_level_fixed_of_slice_fixed H₂ μ hμ c hC₂ (Subgroup.inclusion h₂ k) v
      (W₂.deck_inclusion_fixed H₂ hC₂ v.val K h₂ hs k)
  have he₁ (k : K) (x : W₁.Level μ c) : W₁.levelAnchor μ c (k•x)=ψ.action (k:G) (W₁.levelAnchor μ c x) :=
    W₁.deck_level_anchor_equivariant H₁ μ hμ c hC₁ (Subgroup.inclusion h₁ k) x
  have he₂ (k : K) (x : W₂.Level μ c) : W₂.levelAnchor μ c (k•x)=ψ.action (k:G) (W₂.levelAnchor μ c x) :=
    W₂.deck_level_anchor_equivariant H₂ μ hμ c hC₂ (Subgroup.inclusion h₂ k) x
  obtain ⟨P,hp,hI⟩ := W₂.levelProductAnchor_locally_inj μ c v
  obtain ⟨U⟩ := exists_actual_cross_window_finite_invariant_lift A K.subtype hu hv
    (fun k=>(hsm₁ k).continuous) (fun k=>(hsm₂ k).continuous) he₁ he₂ P hp hI
  exact ⟨inferInstance,he,h₁,h₂,hsm₁,hsm₂,hu,hv,g,A,hA,hβ,fun z=>(hP z).2,⟨U⟩,
    actual_cross_window_jet_conjugacy_and_kernel A U hA hsm₁ hsm₂ hu hv⟩

end Original
#print axioms ActualNativeMomentWindow.commonDeckLevelAction
#print axioms exists_actual_original_cross_window_common_stabilizer_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow
