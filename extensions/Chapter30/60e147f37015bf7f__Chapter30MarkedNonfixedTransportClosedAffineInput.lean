import CannasHarness.Chapter30MarkedNonfixedOrbitEndpointTransport

/-! The exact radial primitive and closed signed pencil come from
the original two closed forms on a given invariant affine
realization. This specializes the nonfixed endpoint, not a
construction of the original affine realization or a new tube. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 640000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {E N N' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N) (η' : G →* N' ≃L[ℝ] N')
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "R'" => (splitLinearRepresentation ρ η')

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ N] in
theorem marked_signed_orbit_endpoint_form_of_actual_difference
    (a : X → Y) (B₀ : X → Two) (B₁ : Y → Two') :
    markedSignedOrbitEndpointForm B₀ (markedTwoDifference a B₀ B₁) = markedTwoPullback a B₁ :=
  funext (markedAffinePencil_one_pullback a B₀ B₁)

/-- From native closed input forms and the given invariant affine
realization, the same actual nonfixed signed endpoint pulls back
its genuine terminal form to the source. The primitive and the
endpoint are constructed. No global relative theorem is asserted. -/
theorem actual_marked_nonfixed_signed_endpoint_from_closed_affine
    (A : E → X ≃L[ℝ] Y) (a : OpenPartialHomeomorph X Y)
    (ha : (a : X → Y) = markedAffineJet A)
    (haC : ContDiffOn ℝ ∞ a a.source) (haInv : ∀ g : G, MapsTo (R g) a.source a.source)
    (haCov : ∀ (g : G) (p : X), p ∈ a.source → a (R g p) = R' g (a p))
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    (B₀ : X → Two) (B₁ : Y → Two')
    (h₀ : ContDiffOn ℝ ∞ B₀ a.source) (h₁ : ContDiffOn ℝ ∞ B₁ a.target)
    (hc₀ : ∀ p ∈ a.source, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ q ∈ a.target, markedExteriorTwo B₁ q = 0)
    (hi₀ : ∀ (g : G) (p : X), p ∈ a.source → ∀ u v : X, B₀ (R g p) ![R g u,R g v] = B₀ p ![u,v])
    (hi₁ : ∀ (g : G) (q : Y), q ∈ a.target → ∀ u v : Y, B₁ (R' g q) ![R' g u,R' g v] = B₁ q ![u,v])
    (hMark : ∀ y : E, (y,(0:N)) ∈ a.source →
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧
      (∀ v : E, A y (v,0) = (v,0)) ∧
      (B₁ (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B₀ (y,0))
    (hnd : ∀ y : E, (y,(0:N)) ∈ a.source → markedTwoLeftNondegenerate (B₀ (y,0))) :
    let δ := markedTwoDifference a B₀ B₁
    let α := markedRadialPrimitive δ
    let hM := actual_affine_window_smooth_relative_moser_pencil ρ η η' A a ha haC haInv haCov
      B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark hnd
    let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
    let Φ := markedActualSignedOrbitTimeOne ρ η H
    MarkedNonfixedOrbitEndpointSignedTransport ρ η a.source B₀ δ α Φ ∧
      EqOn (markedTwoPullback Φ (markedTwoPullback a B₁)) B₀ Φ.source ∧
      EqOn (markedTwoPullback Φ.symm B₀) (markedTwoPullback a B₁) Φ.target := by
  let δ := markedTwoDifference a B₀ B₁
  let α := markedRadialPrimitive δ
  let hM := actual_affine_window_smooth_relative_moser_pencil ρ η η' A a ha haC haInv haCov
    B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark hnd
  let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
  obtain ⟨hRad,_,hα,hExt,_⟩ :=
    actual_affine_window_invariant_relative_primitive ρ η η' A a ha haC haInv haCov
      B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark
  have hαAt (p : X) (hp : p ∈ markedRadialCore a.source) : DifferentiableAt ℝ α p :=
    ((hα p hp).contDiffAt (hRad.mem_nhds hp)).differentiableAt (by simp)
  have T := actual_marked_nonfixed_orbit_signed_endpoint_transport ρ η H hM hαAt hExt
  have hΩ : markedSignedOrbitEndpointForm B₀ δ = markedTwoPullback a B₁ :=
    marked_signed_orbit_endpoint_form_of_actual_difference a B₀ B₁
  refine ⟨T,?_,?_⟩
  · rw [← hΩ]
    exact T.forwardPullback
  · rw [← hΩ]
    exact T.reversePullback

end Cannas.ActualCoisotropicAffine
