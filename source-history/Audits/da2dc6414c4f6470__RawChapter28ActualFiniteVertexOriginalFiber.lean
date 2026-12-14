import CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualFixedOrbitFiberPointWindows
open CannasHarness.Chapter28ActualFiniteVertexOriginalFiber
open CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber

theorem raw_original_fixed_fibre_has_actual_ambient_singleton_window {G M E : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : M → E) (hInv : ∀ (g : G) (q : M), μ (g • q) = μ q) (p : M)
    (c : OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) (Quotient.mk'' p))
    (hFix : ∀ (g : G), g • p = p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ∩ μ ⁻¹' {μ p} = {p} := by
  exact ⟨_,actualFixedRepresentativeFiber_chart_window μ hInv (μ p) p rfl c hFix⟩

theorem raw_actual_vertex_fibre_subtype_is_finite_discrete {D E G M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [MulAction G M]
    [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [PreconnectedSpace G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → D →L[ℝ] ℝ) (hInv : ∀ (g : G) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ) (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : G×M ↦ gp.1 • gp.2))
    (b : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ (p : M) (u : E), (∀ y : E, b p u y = 0) → u = 0)
    (hHam : ∀ (p : M) (X : D) (u : E),
      b p ((show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ g • p) 1) X) u =
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (v : originalRangeExtremePoints (range μ)) :
    DiscreteTopology ↥(μ ⁻¹' {v.val}) ∧ Finite ↥(μ ⁻¹' {v.val}) ∧
      ∀ p ∈ μ ⁻¹' {v.val}, ∀ g : G, g • p = p := by
  obtain ⟨_,_,hD,hFin,hFix⟩ :=
    actualOriginalExtremeFiber_native_finite_discrete μ hInv hμ hC w hAct b hND hHam v.val v.property
  exact ⟨isDiscrete_iff_discreteTopology.mp hD,finite_coe_iff.mpr hFin,hFix⟩

local notation "Dₙ" n => (Fin n → ℝ)
local notation "Vₙ" n => ActualBookUnitMoment n
local notation "Tₙ" n => ActualBookUnitTorus n

theorem raw_actual_scalar_minimum_preconnected_hypothesis_implies_vertex_representative_unique
    {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (Dₙ n) (Tₙ n)] [LieGroup 𝓘(ℝ,Dₙ n) ∞ (Tₙ n)] [MulAction (Tₙ n) M]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → Vₙ n) (hInv : ∀ (g : Tₙ n) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vₙ n) ∞ μ) (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient (Tₙ n) M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : (Tₙ n)×M ↦ gp.1 • gp.2))
    (b : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hND : ∀ (p : M) (u : E), (∀ y : E, b p u y = 0) → u = 0)
    (hHam : ∀ (p : M) (X : Dₙ n) (u : E), b p
        ((show (Dₙ n) →L[ℝ] E from mfderiv 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E) (fun g : Tₙ n ↦ g • p) 1) X) u =
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (p q : M) (hp : μ p ∈ originalRangeExtremePoints (range μ)) (hq : μ q = μ p)
    (z : Fin n → ℤ)
    (hz : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p))
    (hConn : IsPreconnected {x : M | μ x (actualBookIntegralLieEmbedding n z) =
      μ p (actualBookIntegralLieEmbedding n z)}) :
    q = p := by
  obtain ⟨_,_,_,_,hUnique⟩ :=
    actualBookExtremeScalarMinimum_discrete_and_preconnected_iff_original_singleton μ hInv hμ hC w hAct b hND hHam
      p hp z hz
  have hF : μ ⁻¹' {μ p} = {p} := hUnique.mp hConn
  have h : q ∈ μ ⁻¹' {μ p} := hq
  rw [hF] at h
  exact h

#print axioms raw_original_fixed_fibre_has_actual_ambient_singleton_window
#print axioms raw_actual_vertex_fibre_subtype_is_finite_discrete
#print axioms raw_actual_scalar_minimum_preconnected_hypothesis_implies_vertex_representative_unique
