import CannasHarness.Chapter30MarkedNativeMomentOnRadialCore

/-! Restrict exactly the previously constructed compact-orbit comparison
to the actual open normal-radial core of its true source. The old
comparison, not a newly chosen equality locus or comparison, has the
two original moments on these precise open neighborhoods. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 660000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

variable {E N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)

/-- The actual same-map restriction, with no artificial
extension at the boundary of the radial core. -/
def markedMomentRadialRestriction (d : OpenPartialHomeomorph X Y) :
    OpenPartialHomeomorph X Y :=
  d.restrOpen (markedRadialCore d.source) (markedRadialCore_isOpen d.open_source)

omit [NormedSpace ℝ N₁] in
theorem marked_moment_radial_restriction_domains (d : OpenPartialHomeomorph X Y) :
    (markedMomentRadialRestriction d).source = markedRadialCore d.source ∧
    (markedMomentRadialRestriction d).target = d '' markedRadialCore d.source := by
  have hs : (markedMomentRadialRestriction d).source = markedRadialCore d.source := by
    change d.source ∩ markedRadialCore d.source = markedRadialCore d.source
    exact inter_eq_right.mpr (markedRadialCore_subset d.source)
  exact ⟨hs,(markedMomentRadialRestriction d).image_source_eq_target.symm.trans
    (congrArg (fun s : Set X => (d : X → Y) '' s) hs)⟩

variable {D G : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η₀)
local notation "R'" => (splitLinearRepresentation ρ η₁)

structure MarkedActualConstructedMomentRestriction
    (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) (x : E)
    (B₀ : X → Two) (B₁ : Y → Two') (μ₀ : X → Dual) (μ₁ : Y → Dual)
    (d e : OpenPartialHomeomorph X Y) : Prop where
  sameRestrictedMap : e = markedMomentRadialRestriction d
  source_eq : e.source = markedRadialCore d.source
  target_eq : e.target = d '' markedRadialCore d.source
  forward_eq : (e : X → Y) = d
  inverse_eq : (e.symm : Y → X) = d.symm
  sourceInOriginal : e.source ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀
  targetInOriginal : e.target ⊆ S₁
  sourceOrbit : markedSplitOrbit ρ η₀ x ⊆ e.source
  targetOrbit : markedSplitOrbit ρ η₁ x ⊆ e.target
  orbitImage : e '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x
  radialInSource : ∀ p ∈ e.source, ∀ t ∈ Icc (0:ℝ) 1, markedRadial (p,t) ∈ e.source
  forwardSmooth : ContDiffOn ℝ ∞ e e.source
  inverseSmooth : ContDiffOn ℝ ∞ e.symm e.target
  forwardPullback : EqOn (markedTwoPullback e B₁) B₀ e.source
  inversePullback : EqOn (markedTwoPullback e.symm B₀) B₁ e.target
  phase : ∀ g : G, MapsTo (R g) e.source e.source ∧ MapsTo (R' g) e.target e.target ∧
    (∀ p ∈ e.source, e (R g p) = R' g (e p)) ∧
    (∀ q ∈ e.target, e.symm (R' g q) = R g (e.symm q))
  forwardMoment : EqOn (μ₁ ∘ e) μ₀ e.source
  inverseMoment : EqOn (μ₀ ∘ e.symm) μ₁ e.target
  markedForward : ∀ y : E, (y,(0:N₀)) ∈ e.source →
    e (y,0) = (y,0) ∧ HasFDerivAt e (A y : X →L[ℝ] Y) (y,0)
  markedReverse : ∀ y : E, (y,(0:N₁)) ∈ e.target →
    e.symm (y,0) = (y,0) ∧ HasFDerivAt e.symm ((A y).symm : Y →L[ℝ] X) (y,0)
  nativeOpenDiffeomorph : ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y)
      (markedComparisonSourceOpens e) (markedComparisonTargetOpens e) ∞,
    ψ.toEquiv = e.toHomeomorphSourceTarget.toEquiv

variable [TopologicalSpace G] [ChartedSpace D G]

/-- The actual world of the previously constructed compact-orbit
comparison supplies the source and target, genuine pullbacks, and
both phase laws. The moment maps and their original Hamiltonian
equations are used on the supplied original patches. Their common
marked values are exactly the original anchor hypothesis. -/
theorem actual_constructed_compact_orbit_moment_radial_restriction
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {a : OpenPartialHomeomorph X Y}
    {Φ : OpenPartialHomeomorph X X} {d : OpenPartialHomeomorph X Y}
    (H : MarkedConstructedCompactOrbitComparison ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ a Φ d)
    (μ₀ : X → Dual) (μ₁ : Y → Dual)
    (H₀ : MarkedNativeHamiltonianOn R S₀ B₀ μ₀)
    (H₁ : MarkedNativeHamiltonianOn R' S₁ B₁ μ₁)
    (hAnchor : ∀ y : E, (y,(0:N₀)) ∈ S₀ → (y,(0:N₁)) ∈ S₁ → μ₁ (y,0) = μ₀ (y,0)) :
    MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d
      (markedMomentRadialRestriction d) := by
  let e := markedMomentRadialRestriction d
  obtain ⟨hs,ht⟩ := marked_moment_radial_restriction_domains d
  have heF : (e : X → Y) = d := rfl
  have heI : (e.symm : Y → X) = d.symm := rfl
  have hS : e.source ⊆ d.source := by rw [hs]; exact markedRadialCore_subset d.source
  have hT : e.target ⊆ d.target := by
    rw [ht]
    rintro _ ⟨p,hp,rfl⟩
    exact d.map_source (markedRadialCore_subset d.source hp)
  have hK : markedSplitOrbit ρ η₀ x ⊆ e.source := by
    rintro _ ⟨g,rfl⟩
    change R g (x,(0:N₀)) ∈ e.source
    have hOrig : R g (x,(0:N₀)) ∈ d.source := H.sourceOrbit ⟨g,rfl⟩
    rw [splitLinearRepresentation_apply,map_zero] at hOrig ⊢
    rw [hs]
    exact (markedRadialCore_mark_iff d.source (ρ g x)).2 hOrig
  have hImage : e '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x := by
    rw [heF]
    exact H.orbitImage
  have hK' : markedSplitOrbit ρ η₁ x ⊆ e.target := by
    rw [← hImage]
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (hK hp)
  have hPhase (g : G) : MapsTo (R g) e.source e.source := by
    rw [hs]
    exact markedRadialCore_split_invariant ρ η₀ d.source (fun k => (H.comparison.phase k).1) g
  have hPhase' (g : G) : MapsTo (R' g) e.target e.target := by
    rw [← e.image_source_eq_target]
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨R g p,hPhase g hp,?_⟩
    rw [heF]
    exact (H.comparison.phase g).2.2.1 p (hS hp)
  have hC : ContDiffOn ℝ ∞ e e.source := H.comparison.forwardSmooth.mono hS
  have hI : ContDiffOn ℝ ∞ e.symm e.target := H.comparison.reverseSmooth.mono hT
  have hAnchor' (y : E) (hy : (y,(0:N₀)) ∈ d.source) : μ₁ (y,0) = μ₀ (y,0) := by
    have hyT : d (y,0) ∈ S₁ := H.targetInOriginal (d.map_source hy)
    rw [(H.comparison.markedForward y hy).1] at hyT
    exact hAnchor y (H.sourceInOriginal hy).2 hyT
  have hm := marked_native_moment_equality_on_retained_radial_core ρ η₀ η₁ d
    H.comparison.forwardSmooth (fun g => (H.comparison.phase g).2.2.1)
    H.comparison.forwardPullback (H₀.mono fun _ hp => (H.sourceInOriginal hp).2)
    (H₁.mono H.targetInOriginal) (fun y hy => (H.comparison.markedForward y hy).1) hAnchor'
  have hmF : EqOn (μ₁ ∘ e) μ₀ e.source := by
    rw [heF,hs]
    exact hm
  have hmI : EqOn (μ₀ ∘ e.symm) μ₁ e.target := by
    intro q hq
    have h := hmF (e.map_target hq)
    change μ₁ (e (e.symm q)) = μ₀ (e.symm q) at h
    rw [e.right_inv hq] at h
    exact h.symm
  refine ⟨rfl,hs,ht,heF,heI,hS.trans H.sourceInOriginal,hT.trans H.targetInOriginal,
    hK,hK',hImage,?_,hC,hI,H.comparison.forwardPullback.mono hS,H.comparison.reversePullback.mono hT,
    ?_,hmF,hmI,fun y hy => H.comparison.markedForward y (hS hy),
    fun y hy => H.comparison.markedReverse y (hT hy),?_⟩
  · intro p hp t htime
    rw [hs] at hp ⊢
    exact markedRadialCore_maps_radial d.source hp htime
  · intro g
    exact ⟨hPhase g,hPhase' g,fun p hp => (H.comparison.phase g).2.2.1 p (hS hp),
      fun q hq => (H.comparison.phase g).2.2.2 q (hT hq)⟩
  · exact ⟨markedOpenNativeSmoothDiffeomorph e hC hI,markedOpenNativeSmoothDiffeomorph_toEquiv e hC hI⟩

end Cannas.ActualCoisotropicAffine
