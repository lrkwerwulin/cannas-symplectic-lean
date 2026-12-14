import CannasHarness.Chapter30MarkedActualCompactOrbitAffineRealization
import CannasHarness.Chapter30MarkedNonfixedComparisonClosedInput

/-! An actual equivariant symplectic comparison near the whole
marked compact orbit in given split models. The initial affine
map, the relative primitive, and the signed endpoint are all
constructed; the split models and the marked symplectic first-jet
family themselves remain input. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 610000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] {E N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
  (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η₀)
local notation "R'" => (splitLinearRepresentation ρ η₁)

structure MarkedConstructedCompactOrbitComparison
    (A : E → X ≃L[ℝ] Y) (U : Set E) (S₀ : Set X) (S₁ : Set Y) (x : E)
    (B₀ : X → Two) (B₁ : Y → Two')
    (a : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (d : OpenPartialHomeomorph X Y) : Prop where
  affine : MarkedCompactOrbitAffineRealization ρ η₀ η₁ A U S₀ S₁ x a
  comparison : MarkedNonfixedOrbitAffineSymplecticComparison ρ η₀ η₁ A B₀ B₁ a Φ d
  sourceOrbit : markedSplitOrbit ρ η₀ x ⊆ d.source
  targetOrbit : markedSplitOrbit ρ η₁ x ⊆ d.target
  orbitImage : d '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x
  inverseOrbitImage : d.symm '' markedSplitOrbit ρ η₁ x = markedSplitOrbit ρ η₀ x
  sourceInOriginal : d.source ⊆ ((Prod.fst : X → E) ⁻¹' U) ∩ S₀
  targetInOriginal : d.target ⊆ S₁

/-- The actual marked orbital image survives the correction on the
precise returning opens, rather than merely on a germ at one point. -/
theorem marked_constructed_comparison_preserves_original_orbits
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {a : OpenPartialHomeomorph X Y}
    {Φ : OpenPartialHomeomorph X X} {d : OpenPartialHomeomorph X Y}
    (Ha : MarkedCompactOrbitAffineRealization ρ η₀ η₁ A U S₀ S₁ x a)
    (Hd : MarkedNonfixedOrbitAffineSymplecticComparison ρ η₀ η₁ A B₀ B₁ a Φ d) :
    MarkedConstructedCompactOrbitComparison ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ a Φ d := by
  have hAt (g : G) : (ρ g x,(0:N₀)) ∈ a.source := by
    apply Ha.sourceOrbit
    refine ⟨g,?_⟩
    change R g (x,(0:N₀)) = (ρ g x,0)
    rw [splitLinearRepresentation_apply,map_zero]
  have hS : markedSplitOrbit ρ η₀ x ⊆ d.source := by
    rintro _ ⟨g,rfl⟩
    change R g (x,(0:N₀)) ∈ d.source
    rw [splitLinearRepresentation_apply,map_zero]
    exact (Hd.sourceMark (ρ g x)).2 (hAt g)
  have hT : markedSplitOrbit ρ η₁ x ⊆ d.target := by
    rintro _ ⟨g,rfl⟩
    change R' g (x,(0:N₁)) ∈ d.target
    rw [splitLinearRepresentation_apply,map_zero]
    exact (Hd.targetMark (ρ g x)).2 (hAt g)
  have hDA : EqOn d a (markedSplitOrbit ρ η₀ x) := by
    rintro _ ⟨g,rfl⟩
    change d (R g (x,(0:N₀))) = a (R g (x,(0:N₀)))
    rw [splitLinearRepresentation_apply,map_zero]
    have ht := (Hd.sourceMark (ρ g x)).2 (hAt g)
    exact (Hd.markedForward (ρ g x) ht).1.trans (Ha.markedJet (ρ g x) (hAt g)).1.symm
  have hIm : d '' markedSplitOrbit ρ η₀ x = markedSplitOrbit ρ η₁ x :=
    hDA.image_eq.trans Ha.orbitImage
  have hImI : d.symm '' markedSplitOrbit ρ η₁ x = markedSplitOrbit ρ η₀ x := by
    rw [← hIm]
    exact Set.LeftInvOn.image_image (fun _ hp => d.left_inv (hS hp))
  exact ⟨Ha,Hd,hS,hT,hIm,hImI,Hd.sourceInAffine.trans Ha.sourceIn,
    Hd.targetInAffine.trans Ha.targetIn⟩

variable [TopologicalSpace G] [CompactSpace G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ N₀]

/-- No initial affine comparison, closed-difference primitive,
endpoint, or two-form transport is supplied. The original given
open patches may be arbitrary: form covariance is used only when
both points belong to the appropriate original patch. -/
theorem exists_marked_compact_orbit_symplectic_comparison_of_closed_split_forms
    (A : E → X ≃L[ℝ] Y) {U : Set E} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) U)
    (hMark : ∀ y ∈ U, ∀ v : E, A y (v,0) = (v,0))
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη₀ : Continuous (fun q : G × N₀ => η₀ q.1 q.2))
    (hCov : ∀ (g : G) (y : E), y ∈ U → ρ g y ∈ U →
      ∀ w : X, A (ρ g y) (R g w) = R' g (A y w))
    {x : E} (hBase : ∀ g : G, ρ g x ∈ U)
    {S₀ : Set X} {S₁ : Set Y} (hS₀ : IsOpen S₀) (hS₁ : IsOpen S₁)
    (hK₀ : markedSplitOrbit ρ η₀ x ⊆ S₀) (hK₁ : markedSplitOrbit ρ η₁ x ⊆ S₁)
    (B₀ : X → Two) (B₁ : Y → Two')
    (h₀ : ContDiffOn ℝ ∞ B₀ S₀) (h₁ : ContDiffOn ℝ ∞ B₁ S₁)
    (hc₀ : ∀ p ∈ S₀, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ q ∈ S₁, markedExteriorTwo B₁ q = 0)
    (hi₀ : ∀ (g : G) (p : X), p ∈ S₀ → R g p ∈ S₀ →
      ∀ u v : X, B₀ (R g p) ![R g u,R g v] = B₀ p ![u,v])
    (hi₁ : ∀ (g : G) (q : Y), q ∈ S₁ → R' g q ∈ S₁ →
      ∀ u v : Y, B₁ (R' g q) ![R' g u,R' g v] = B₁ q ![u,v])
    (hPair : ∀ y ∈ U, (y,(0:N₀)) ∈ S₀ → (y,(0:N₁)) ∈ S₁ →
      (B₁ (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B₀ (y,0))
    (hnd : ∀ y ∈ U, (y,(0:N₀)) ∈ S₀ → markedTwoLeftNondegenerate (B₀ (y,0))) :
    ∃ (a : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
      (d : OpenPartialHomeomorph X Y),
      MarkedConstructedCompactOrbitComparison ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ a Φ d := by
  obtain ⟨a,Ha⟩ := exists_markedAffine_compact_orbit_open_realization ρ η₀ η₁
    A hU hA hMark hρ hη₀ hCov hBase hS₀ hS₁ hK₀ hK₁
  have hMark' (y : E) (hy : (y,(0:N₀)) ∈ a.source) :
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧
      (∀ v : E, A y (v,0) = (v,0)) ∧
      (B₁ (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B₀ (y,0) := by
    have hyU : y ∈ U := (Ha.sourceIn hy).1
    have haS : a (y,0) ∈ S₁ := Ha.targetIn (a.map_source hy)
    rw [(Ha.markedJet y hy).1] at haS
    exact ⟨(hA y hyU).contDiffAt (hU.mem_nhds hyU),hMark y hyU,
      hPair y hyU (Ha.sourceIn hy).2 haS⟩
  have hi₀' (g : G) (p : X) (hp : p ∈ a.source) (u v : X) :
      B₀ (R g p) ![R g u,R g v] = B₀ p ![u,v] :=
    hi₀ g p (Ha.sourceIn hp).2 (Ha.sourceIn ((Ha.phase g).1 hp)).2 u v
  have hi₁' (g : G) (q : Y) (hq : q ∈ a.target) (u v : Y) :
      B₁ (R' g q) ![R' g u,R' g v] = B₁ q ![u,v] :=
    hi₁ g q (Ha.targetIn hq) (Ha.targetIn ((Ha.phase g).2.1 hq)) u v
  have HC := actual_marked_nonfixed_affine_comparison_from_closed_input ρ η₀ η₁ A a
    Ha.actualMap Ha.forwardSmooth Ha.inverseSmooth (fun g => (Ha.phase g).1)
    (fun g => (Ha.phase g).2.2.1) hρ hη₀ B₀ B₁
    (h₀.mono fun _ hp => (Ha.sourceIn hp).2) (h₁.mono Ha.targetIn)
    (fun p hp => hc₀ p (Ha.sourceIn hp).2) (fun q hq => hc₁ q (Ha.targetIn hq))
    hi₀' hi₁' hMark' (fun y hy => hnd y (Ha.sourceIn hy).1 (Ha.sourceIn hy).2)
  exact ⟨a,_,_,marked_constructed_comparison_preserves_original_orbits ρ η₀ η₁ Ha HC⟩

end Cannas.ActualCoisotropicAffine
