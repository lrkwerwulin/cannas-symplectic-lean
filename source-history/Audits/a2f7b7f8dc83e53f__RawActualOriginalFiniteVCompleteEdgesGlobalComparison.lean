import CannasHarness.Chapter28ActualOriginalFiniteVCompleteEdgesGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalFiniteVCompleteEdgesGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualOriginalFiniteVBookData
open CannasHarness.Chapter28ActualOriginalFiniteVCompleteEdgesGlobalComparison

variable {n : ℕ} {E E' M P : Type}
local notation "K" => Fin n
local notation "D" => CircleProductModel K
local notation "G" => (K → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "W" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

/-- From literal whole incident segment faces with positive lengths,
one exact half-space presentation is obtained for both unchanged
book readouts. Its data include the book integral marks at actual
extreme vertices. No H input or coherence of book marks is assumed. -/
theorem raw_from_literal_whole_edges_same_two_readout_data
    (μ : M → V) (ν : P → V) (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) = convexHull ℝ X)
    (hEdges : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ),
        (∀ i, 0 < len i) ∧ ∀ U : Set W,
          (IsExtreme ℝ (convexHull ℝ X) U ∧ (∃ a b : W, a ≠ b ∧ U = segment ℝ a b) ∧ x ∈ U) ↔
          ∃ j : K, U = segment ℝ x (x + len j • actualBookIntegralEdgeCovector B j)) :
    ∃ A : ActualPrimitiveFacetPresentation K (Z × ℝ) (convexHull ℝ X),
      let Q := finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (A.rows f)) A.bounds A.indices
      range (actualOriginalActiveFaceMoment μ) = Q ∧
      range (actualOriginalActiveFaceMoment ν) = Q ∧
      (∀ x ∈ Q.extremePoints ℝ, ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices x) ∧
      Nonempty M ∧ Nonempty P := by
  have hInc : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x B len :=
    hEdges
  obtain ⟨hM,hP,A,hA₀,hA₁,hVertices⟩ :=
    exists_actualOriginalFiniteV_commonBookData μ ν X hFin hNe hImage₀ hImage₁ hInc
  exact ⟨A,hA₀,hA₁,hVertices,hM,hP⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace K
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold K

/-- From the original native equal image and one genuine finite-V
identification, verify that comparison is on both full original
spaces with the original actions and original moment maps, in
both directions. The forward pullback is the original symplectic
form, not just equality of the moment polytopes. -/
theorem raw_original_finiteV_complete_edges_two_way_comparison
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1)
    (hDim₀ : finrank ℝ E = 2*n)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1)
    (hDim₁ : finrank ℝ E' = 2*n)
    (hSame : range μ = range ν) (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hImage : range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X)
    (hEdges : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x B len)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      (∀ x : M, ν (e x) = μ x) ∧ (∀ y : P, μ (e.symm y) = ν y) ∧
      (∀ (g : G) (x : M), e (ψ.action g x) = φ.action g (e x)) ∧
      (∀ (g : G) (y : P), e.symm (φ.action g y) = ψ.action g (e.symm y)) ∧
      ∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x := by
  obtain ⟨hH,e,hs,ht,hm,ha,hform⟩ :=
    exists_actualNativeFullComparison_ofSameOriginalMomentImageFiniteVEdges ψ Ω μ hψ hμ hEff₀ hDim₀
      φ ζ ν hφ hν hEff₁ hDim₁ hSame X hFin hNe hImage hEdges hConn₀ hConn₁
  have hInv (y : P) : e (e.symm y) = y := e.right_inv (by rw [ht]; exact mem_univ y)
  refine ⟨hH,e,hs,ht,hm,?_,ha,?_,hform⟩
  · intro y
    exact (hm _).symm.trans (congrArg ν (hInv y))
  · intro g y
    apply e.injOn (by rw [hs]; exact mem_univ _) (by rw [hs]; exact mem_univ _)
    rw [hInv,ha,hInv]

#print axioms raw_from_literal_whole_edges_same_two_readout_data
#print axioms raw_original_finiteV_complete_edges_two_way_comparison
end CannasHarness.RawActualOriginalFiniteVCompleteEdgesGlobalComparison
