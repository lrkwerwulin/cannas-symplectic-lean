import CannasHarness.Chapter30MarkedNonfixedOrbitAffineComparison

/-! Actual native local affine comparison from closed forms on
the supplied cross-model realization. The computed radial primitive
and signed endpoint are the exact previous ones. -/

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

/-- The spatially smooth nonfixed comparison on the exact two returning
opens, composed with the given cross-model affine comparison. No initial
affine realization, normal geometry or tube is constructed here. -/
theorem actual_marked_nonfixed_affine_comparison_from_closed_input
    (A : E → X ≃L[ℝ] Y) (a : OpenPartialHomeomorph X Y)
    (ha : (a : X → Y) = markedAffineJet A)
    (haC : ContDiffOn ℝ ∞ a a.source) (haI : ContDiffOn ℝ ∞ a.symm a.target)
    (haInv : ∀ g : G, MapsTo (R g) a.source a.source)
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
    let hM := actual_affine_window_smooth_relative_moser_pencil ρ η η' A a ha haC haInv haCov
      B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark hnd
    let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
    let Φ := markedActualSignedOrbitTimeOne ρ η H
    MarkedNonfixedOrbitAffineSymplecticComparison ρ η η' A B₀ B₁ a Φ
      (markedAffineEndpointComposition a Φ) := by
  let hM := actual_affine_window_smooth_relative_moser_pencil ρ η η' A a ha haC haInv haCov
    B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark hnd
  let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
  let Φ := markedActualSignedOrbitTimeOne ρ η H
  have T := (actual_marked_nonfixed_signed_endpoint_from_closed_affine ρ η η' A a ha haC haInv haCov
    hρ hη B₀ B₁ h₀ h₁ hc₀ hc₁ hi₀ hi₁ hMark hnd).1
  exact actual_marked_nonfixed_orbit_affine_comparison ρ η η' A a ha haC haI haCov
    (fun y hy => ⟨(hMark y hy).1,(hMark y hy).2.1⟩) (B₁ := B₁) rfl h₁ hc₁ hM Φ T

end Cannas.ActualCoisotropicAffine
