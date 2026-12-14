import CannasHarness.Chapter30MarkedInvariantAffineDifference
import CannasHarness.Chapter30MarkedInvariantRelativePrimitive

/-! Apply the genuine invariant radial primitive to the actual signed
difference of two original coordinate forms on the affine IFT
window. Equivariance of the derivative is derived by differentiating
the genuine open-domain affine comparison identity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {G : Type*} [Group G] {E N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "A₀" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "A₁" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

section Action
variable (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
local notation "R₀" => (splitLinearRepresentation ρ η₀)
local notation "R₁" => (splitLinearRepresentation ρ η₁)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ N₀]

/-- Primitive of the actual signed difference on the same affine
comparison source. Its full ambient one-jet vanishes on the entire
marked zero slice of the window. No flow or off-slice
symplectomorphism is asserted. -/
theorem actual_affine_window_invariant_relative_primitive
    (A : E → X ≃L[ℝ] Y) (e : OpenPartialHomeomorph X Y)
    (he : (e : X → Y) = markedAffineJet A)
    (hs : ContDiffOn ℝ ∞ e e.source)
    (hinv : ∀ g : G, MapsTo (R₀ g) e.source e.source)
    (heq : ∀ (g : G) (p : X), p ∈ e.source → e (R₀ g p) = R₁ g (e p))
    (B₀ : X → A₀) (B₁ : Y → A₁)
    (h₀ : ContDiffOn ℝ ∞ B₀ e.source) (h₁ : ContDiffOn ℝ ∞ B₁ e.target)
    (hc₀ : ∀ p ∈ e.source, markedExteriorTwo B₀ p = 0)
    (hc₁ : ∀ p ∈ e.target, markedExteriorTwo B₁ p = 0)
    (h₀inv : ∀ (g : G) (p : X), p ∈ e.source → ∀ u v : X, B₀ (R₀ g p) ![R₀ g u,R₀ g v] = B₀ p ![u,v])
    (h₁inv : ∀ (g : G) (q : Y), q ∈ e.target → ∀ u v : Y, B₁ (R₁ g q) ![R₁ g u,R₁ g v] = B₁ q ![u,v])
    (hMark : ∀ x : E, (x,(0 : N₀)) ∈ e.source →
      ContDiffAt ℝ ∞ (fun y => (A y : X →L[ℝ] Y)) x ∧
      (∀ t : E, A x (t,0) = (t,0)) ∧
      (B₁ (x,0)).compContinuousLinearMap (A x : X →L[ℝ] Y) = B₀ (x,0)) :
    let δ := markedTwoDifference e B₀ B₁
    let V := markedRadialCore e.source
    let α := markedRadialPrimitive δ
    IsOpen V ∧ V ⊆ e.source ∧ ContDiffOn ℝ ∞ α V ∧
      (∀ p ∈ V, markedExteriorOne α p = δ p) ∧
      (∀ x : E, (x,(0 : N₀)) ∈ e.source →
        α (x,0) = 0 ∧ HasFDerivAt α (0 : X →L[ℝ] (X →L[ℝ] ℝ)) (x,0)) ∧
      ∀ (g : G) (p : X), p ∈ V → ∀ v : X, α (R₀ g p) (R₀ g v) = α p v := by
  let δ := markedTwoDifference e B₀ B₁
  obtain ⟨hd,hc,hz,hInv⟩ := actual_affine_window_closed_relative_difference ρ η₀ η₁ A e
    he hs hinv heq B₀ B₁ h₀ h₁ hc₀ hc₁ h₀inv h₁inv hMark
  refine ⟨markedRadialCore_isOpen e.open_source,markedRadialCore_subset e.source,
    markedRadialPrimitive_smoothOn e.open_source hd,
    fun p hp => markedRadialPrimitive_exterior e.open_source hd hc hz hp,
    fun x hx => ⟨markedRadialPrimitive_zero δ x,
      markedRadialPrimitive_hasFDerivAt_zero e.open_source hd x hx (hz x hx)⟩, ?_⟩
  intro g p hp v
  exact markedRadialPrimitive_split_invariant ρ η₀ hd hinv hInv g hp v

end Action
end Cannas.ActualCoisotropicAffine
