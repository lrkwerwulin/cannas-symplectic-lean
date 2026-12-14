import CannasHarness.Chapter30MarkedGlueNativeLocalRealizations

/-! Actual compact marked orbits in the represented split models
and the genuine local affine jets along them. The orbit line is not
assumed fixed, and no common injective neighborhood is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped ContDiff Topology

section Orbits
variable {G E N : Type} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)

def markedSplitOrbit (x : E) : Set (E × N) :=
  range (fun g : G => splitLinearRepresentation ρ η g (x,0))

theorem markedSplitOrbit_invariant (x : E) (g : G) :
    MapsTo (splitLinearRepresentation ρ η g) (markedSplitOrbit ρ η x) (markedSplitOrbit ρ η x) := by
  rintro _ ⟨k,rfl⟩
  refine ⟨g*k,?_⟩
  change splitLinearRepresentation ρ η (g*k) (x,0) =
    splitLinearRepresentation ρ η g (splitLinearRepresentation ρ η k (x,0))
  rw [map_mul]
  rfl

theorem markedSplitOrbit_isCompact [TopologicalSpace G] [CompactSpace G]
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2)) (x : E) :
    IsCompact (markedSplitOrbit ρ η x) :=
  isCompact_range ((splitLinearRepresentation_continuous ρ η hρ hη).comp
    (continuous_id.prodMk continuous_const))

end Orbits

variable {G E N₀ N₁ : Type} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "R" => (splitLinearRepresentation ρ η₀)
local notation "R'" => (splitLinearRepresentation ρ η₁)

theorem markedAffineJet_injOn_marked_orbit (A : E → X ≃L[ℝ] Y) (x : E) :
    InjOn (markedAffineJet A) (markedSplitOrbit ρ η₀ x) := by
  rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
  simp only [splitLinearRepresentation_apply,map_zero,markedAffineJet_onZero]
  intro h
  exact Prod.ext (congrArg (Prod.fst : Y → E) h) rfl

theorem markedAffineJet_image_marked_orbit (A : E → X ≃L[ℝ] Y) (x : E) :
    markedAffineJet A '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x := by
  ext q
  constructor
  · rintro ⟨p,⟨g,rfl⟩,rfl⟩
    exact ⟨g,by simp only [splitLinearRepresentation_apply,map_zero,markedAffineJet_onZero]⟩
  · rintro ⟨g,rfl⟩
    refine ⟨R g (x,0),⟨g,rfl⟩,?_⟩
    simp only [splitLinearRepresentation_apply,map_zero,markedAffineJet_onZero]

structure MarkedAffineOrbitLocalWindow
    (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y)
    (e : OpenPartialHomeomorph X Y) : Prop where
  actualMap : (e : X → Y) = markedAffineJet A
  sourceSub : e.source ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀
  targetSub : e.target ⊆ S₁
  forwardSmooth : ContDiffOn ℝ ∞ e e.source
  inverseSmooth : ContDiffOn ℝ ∞ e.symm e.target

def markedAffineOrbitWindowUnion (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) : Set X :=
  {p | ∃ e : OpenPartialHomeomorph X Y, MarkedAffineOrbitLocalWindow A U S₀ S₁ e ∧ p ∈ e.source}

theorem markedAffineOrbitWindowUnion_isOpen (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) :
    IsOpen (markedAffineOrbitWindowUnion A U S₀ S₁) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨e,hE,hp⟩
  exact mem_of_superset (e.open_source.mem_nhds hp) (fun _ hq => ⟨e,hE,hq⟩)

theorem markedAffineOrbitWindowUnion_sourceSub (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) :
    markedAffineOrbitWindowUnion A U S₀ S₁ ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀ := by
  rintro _ ⟨e,hE,hp⟩
  exact hE.sourceSub hp

theorem markedAffineOrbitWindowUnion_mapsTo (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) :
    MapsTo (markedAffineJet A) (markedAffineOrbitWindowUnion A U S₀ S₁) S₁ := by
  rintro p ⟨e,hE,hp⟩
  rw [← hE.actualMap]
  exact hE.targetSub (e.map_source hp)

theorem marked_orbit_subset_actual_affine_windows [CompleteSpace E] [CompleteSpace N₀]
    (A : E → X ≃L[ℝ] Y) {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun x => (A x : X →L[ℝ] Y)) U)
    (hMark : ∀ x ∈ U, ∀ v : E, A x (v,0) = (v,0))
    {x : E} (hBase : ∀ g : G, ρ g x ∈ U)
    {S₀ : Set X} {S₁ : Set Y} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hK₀ : markedSplitOrbit ρ η₀ x ⊆ S₀) (hK₁ : markedSplitOrbit ρ η₁ x ⊆ S₁) :
    markedSplitOrbit ρ η₀ x ⊆ markedAffineOrbitWindowUnion A U S₀ S₁ := by
  rintro _ ⟨g,rfl⟩
  have h₀ := hK₀ (show R g (x,0) ∈ markedSplitOrbit ρ η₀ x from ⟨g,rfl⟩)
  have h₁ := hK₁ (show R' g (x,0) ∈ markedSplitOrbit ρ η₁ x from ⟨g,rfl⟩)
  simp only [splitLinearRepresentation_apply,map_zero] at h₀ h₁ ⊢
  obtain ⟨e,he,_,hMap,hSub,hTar,hF,hI⟩ :=
    exists_markedAffine_open_realization A hU hA hMark (hBase g) hS₀ hS₁ h₀ h₁
  exact ⟨e,⟨hMap,hSub,hTar,hF,hI⟩,he⟩

end Cannas.ActualCoisotropicAffine
