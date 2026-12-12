import CannasHarness.Chapter28MomentComparisonSymplectic

/-!
# Actual regular-orbit local uniqueness, for two original toric manifolds

This is a genuine regular-locus ingredient toward Chapter28 Theorem28.2
injectivity, not the global/singular-orbit Delzant uniqueness theorem. The
actual smooth comparison is constructed from the two normalized charts.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularOrbitLocalUniqueness
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28CircleProductExponential
open CannasHarness.Chapter28CircleProductNormalizedMoment
open CannasHarness.Chapter28MomentProductComparison
open CannasHarness.Chapter28MomentComparisonSymplectic

section Bundle
variable {D G E F M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- An actual local comparison on saturated neighborhoods of the two whole
original orbits, preserving the original moments and native two-forms. -/
structure RegularOrbitSymplecticComparison
    (ψ₁ : SmoothAction D G E M) (ψ₂ : SmoothAction D G F N)
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (μ₁ : M → D →L[ℝ] ℝ) (μ₂ : N → D →L[ℝ] ℝ) (p₁ : M) (p₂ : N) where
  map : OpenPartialHomeomorph M N
  source_center : p₁ ∈ map.source
  target_center : p₂ ∈ map.target
  center : map p₁ = p₂
  source_saturated : ∀ (g : G) (x : M), x ∈ map.source → ψ₁.action g x ∈ map.source
  target_saturated : ∀ (g : G) (x : N), x ∈ map.target → ψ₂.action g x ∈ map.target
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ map map.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ map.symm map.target
  equivariant : ∀ (g : G) (x : M), x ∈ map.source → map (ψ₁.action g x) = ψ₂.action g (map x)
  moment : ∀ x ∈ map.source, μ₂ (map x) = μ₁ x
  form : ∀ x ∈ map.source, ∀ u v : E,
    Form.eval₂ (Form.pullback map w₂.form) x u v = Form.eval₂ w₁.form x u v
end Bundle

variable (n : ℕ) {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- TWO original symplectic-toric manifolds for the genuine standard Circle
product, at native regular points with the same original moment value, have
an ACTUAL equivariant, moment-preserving, symplectic local diffeomorphism
between saturated neighborhoods of their ENTIRE original orbits.
No local charts, comparison, freeness, primitive or gauge is supplied. -/
theorem exists_actual_regularOrbit_symplecticComparison
    (ψ₁ : SmoothAction (CirclePowerModel n) (CirclePower n) E M)
    (ψ₂ : SmoothAction (CirclePowerModel n) (CirclePower n) F N)
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (μ₁ : M → CirclePowerModel n →L[ℝ] ℝ) (μ₂ : N → CirclePowerModel n →L[ℝ] ℝ)
    (ht₁ : IsSymplecticToric ψ₁ w₁ μ₁) (ht₂ : IsSymplecticToric ψ₂ w₂ μ₂)
    (p₁ : M) (p₂ : N)
    (hr₁ : Function.Surjective (momentLinear (E := E) μ₁ p₁))
    (hr₂ : Function.Surjective (momentLinear (E := F) μ₂ p₂))
    (hc : μ₁ p₁ = μ₂ p₂) :
    Nonempty (RegularOrbitSymplecticComparison ψ₁ ψ₂ w₁ w₂ μ₁ μ₂ p₁ p₂) := by
  obtain ⟨_,_,C₁,_,_,hcanon₁⟩ :=
    exists_actual_circleProduct_normalizedMomentProduct n ψ₁ w₁ μ₁ ht₁ p₁ hr₁
  obtain ⟨_,_,C₂,_,_,hcanon₂⟩ :=
    exists_actual_circleProduct_normalizedMomentProduct n ψ₂ w₂ μ₂ ht₂ p₂ hr₂
  let W := C₁.U ∩ C₂.U
  have hW : IsOpen W := C₁.base_open.inter C₂.base_open
  have hp₁ : μ₁ p₁ ∈ W := ⟨C₁.base_center,hc.symm ▸ C₂.base_center⟩
  have hp₂ : μ₂ p₂ ∈ W := ⟨hc ▸ C₁.base_center,C₂.base_center⟩
  let A := restrictBase C₁ W hW (fun _ hξ ↦ hξ.1) hp₁
  let B := restrictBase C₂ W hW (fun _ hξ ↦ hξ.2) hp₂
  have hAB : A.U = B.U := rfl
  let e := momentComparison A B
  have hsrc : e.source = A.product.target := momentComparison_source A B hAB
  have htgt : e.target = B.product.target := momentComparison_target A B hAB
  have hω : ∀ (g : CirclePower n) (ξ : CirclePowerModel n →L[ℝ] ℝ), ξ ∈ A.U →
      ∀ u v : CirclePowerModel n × (CirclePowerModel n →L[ℝ] ℝ),
      productTwoForm A w₁ (g,ξ) ![u,v] = productTwoForm B w₂ (g,ξ) ![u,v] := by
    intro g ξ hξ u v
    change productTwoForm C₁ w₁ (g,ξ) ![u,v] = productTwoForm C₂ w₂ (g,ξ) ![u,v]
    exact (hcanon₁ g ξ hξ.1 u v).trans (hcanon₂ g ξ hξ.2 u v).symm
  refine ⟨⟨e,?_,?_,momentComparison_center A B hc,?_,?_,
    momentComparison_smooth A B,momentComparison_inverse_smooth A B,?_,?_,?_⟩⟩
  · rw [hsrc]
    exact region_contains_original_point A
  · rw [htgt]
    exact region_contains_original_point B
  · intro g x hx
    exact momentComparison_source_saturated A B hAB g hx
  · intro g x hx
    exact momentComparison_target_saturated A B hAB g hx
  · intro g x hx
    exact momentComparison_equivariant A B g hx
  · intro x hx
    exact momentComparison_moment A B hx
  · intro x hx u v
    exact momentComparison_pullback A B w₁ w₂ hω hx u v

end CannasHarness.Chapter28RegularOrbitLocalUniqueness
