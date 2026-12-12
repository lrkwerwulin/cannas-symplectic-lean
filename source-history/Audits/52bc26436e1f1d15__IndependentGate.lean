import CannasHarness.Chapter27ActualOriginalRegularLeafConnectedLevels

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf.Raw
open Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

section Native
variable {I J M : Type*} [Fintype I] [Fintype J] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- Literal original assumptions: actual connected lower fibre, exact
native regularity, original moment geometry, no Q symplectic structure. -/
theorem literal_actual_original_connected_regular_lower_leaf_levels :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (ξ : CircleProductModel J →L[ℝ] ℝ),
        let P := fun q => integerTransposeCovector A (μ q)
        (∀ q : M, P q=ξ → Surjective (show E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) from
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P q)) →
        IsConnected {q : M | P q=ξ} →
        ∀ t : ℝ, IsPreconnected {q : M | P q=ξ ∧ μ q X=t} :=
  actual_original_connected_regular_lower_leaf_height_levels

/-- An attained height condition is actual connectedness, not merely
preconnectedness possibly vacuous on an empty original level. -/
theorem actual_containing_point_fibre_connected :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        let P := fun q => integerTransposeCovector A (μ q)
        (∀ q : M, P q=P p → Surjective (show E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) from
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P q)) →
        IsConnected {q : M | P q=P p} →
        IsConnected {q : M | P q=P p ∧ μ q X=μ p X} := by
  letI := standardCircleProductChartedSpace I
  intro A ψ w μ hμ X p P hReg hConn
  exact ⟨⟨p,rfl,rfl⟩,
    actual_original_connected_regular_lower_leaf_height_levels A ψ w μ hμ X (P p) hReg hConn (μ p X)⟩
end Native

section Charts
variable {Y Z M : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace Z] [Zero Y]

/-- The canonical inherited-source equality can be used literally,
including the actual target-zero preimage. -/
theorem actual_projection_leaf_chart_domains
    (P : M → Y) (p : M) (e : OpenPartialHomeomorph M (Y × Z))
    (hE : ∀ q ∈ e.source, P q=P p ↔ (e q).1=0) :
    ∃ d : OpenPartialHomeomorph {q : M // P q=P p} Z,
      d.source = (Subtype.val ⁻¹' e.source) ∧
      d.target = (fun z : Z => ((0 : Y),z)) ⁻¹' e.target ∧
      ∀ q : {q : M // P q=P p}, d q=(e (q : M)).2 :=
  actual_projection_ambient_to_inherited_leaf P p e hE
end Charts

section Bands
variable {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [ConnectedSpace Q]

/-- Endpoints supplied as actual points produce an actual connected
closed sub-band without a product or regular-value premise. -/
theorem actual_two_points_closed_subband_connected (f : Q → ℝ) (hf : Continuous f)
    (hF : ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ))) (x y : Q) (hxy : f x≤f y) :
    IsConnected (f ⁻¹' Icc (f x) (f y)) :=
  actual_connected_level_range_closed_subband f hf hF (f x) (f y) hxy ⟨x,rfl⟩ ⟨y,rfl⟩
end Bands

#print axioms literal_actual_original_connected_regular_lower_leaf_levels
#print axioms actual_containing_point_fibre_connected
#print axioms actual_projection_leaf_chart_domains
#print axioms actual_two_points_closed_subband_connected
end CannasHarness.Smooth.Ch27ActualRegularLeaf.Raw
