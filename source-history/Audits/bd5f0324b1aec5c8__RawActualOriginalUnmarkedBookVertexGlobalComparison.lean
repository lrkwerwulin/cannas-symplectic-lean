import CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalUnmarkedBookVertexGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualBookVertexInwardInterior
open CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison

variable {N F E E' M P : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "W" => ((N → ℝ) →L[ℝ] ℝ)

/-- The ray starts at a literally attained original vertex.
Every sufficiently small positive-time point comes from an
actual point of the same original source, not just a fitted cone. -/
theorem raw_original_attained_strict_inward_ray [TopologicalSpace M] [CompactSpace M]
    (μ : M → V) (hμC : Continuous μ) (p₀ : M)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∃ (p : M) (d : W) (r : ℝ), 0 < r ∧
      actualOriginalActiveFaceMoment μ p ∈ Set.extremePoints ℝ
        (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows) ∧
      ∀ t ∈ Ioo 0 r, ∃ q : M,
        actualOriginalActiveFaceMoment μ q = actualOriginalActiveFaceMoment μ p + t • d ∧
          ∀ f ∈ rows, actualOriginalActiveFaceMoment μ q (realIntegerLatticePoint (normals f)) < bound f := by
  obtain ⟨p,v,d,r,hp,hv,_hd,hr,hRay⟩ :=
    exists_actualOriginalBookVertex_attained_inwardRay μ hμC p₀ normals bound rows hImage hVertices
  refine ⟨p,d,r,hr,hp.symm ▸ hv,?_⟩
  intro t ht
  have hy := (hRay t ht).1
  have hY : v + t • d ∈ range (actualOriginalActiveFaceMoment μ) :=
    hImage.symm ▸ (interior_subset hy)
  obtain ⟨q,hq⟩ := hY
  refine ⟨q,?_ ,?_⟩
  · rwa [hp]
  · rw [hq]
    exact (hRay t ht).2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [Nonempty M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable (ψ : SmoothAction (CircleProductModel N) (N → Circle) E M) (Ω : SymplecticForm E M)
  (μ : M → CircleProductModel N →L[ℝ] ℝ)
  (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
  (hEff₀ : ∀ g : N → Circle, (∀ x : M, ψ.action g x = x) → g = 1)
  (hDim₀ : finrank ℝ E = 2 * Fintype.card N)
  (φ : SmoothAction (CircleProductModel N) (N → Circle) E' P) (ζ : SymplecticForm E' P)
  (ν : P → CircleProductModel N →L[ℝ] ℝ)
  (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
  (hEff₁ : ∀ g : N → Circle, (∀ y : P, φ.action g y = y) → g = 1)
  (hDim₁ : finrank ℝ E' = 2 * Fintype.card N)
  (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
local notation "Q" => finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows

include hψ hμ hEff₀ hDim₀ hφ hν hEff₁ hDim₁

/-- Both actual smooth maps and both actual pointwise moment
directions are retained. There are no auxiliary marks or an
interior hypothesis. -/
theorem raw_original_two_unmarked_comparison_and_inverse
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) = Q)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) = Q)
    (hConn₀ : ∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set V)))
    (hConn₁ : ∀ η ∈ range ν, IsPreconnected (ν ⁻¹' ({η} : Set V)))
    (hVertices : ∀ v ∈ Set.extremePoints ℝ Q, ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ (e : M → P) ∧
      ContMDiff 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ (e.symm : P → M) ∧
      (∀ x : M, ν (e x) = μ x) ∧ (∀ y : P, μ (e.symm y) = ν y) ∧
      (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨_hRange,_hH,e,hs,ht,hm,ha,hform⟩ :=
    exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks ψ Ω μ hψ hμ hEff₀ hDim₀
      φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁ hConn₀ hConn₁ hVertices
  have he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ (e : M → P) :=
    contMDiffOn_univ.mp (hs ▸ e.contMDiffOn_toFun)
  have hei : ContMDiff 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ (e.symm : P → M) :=
    contMDiffOn_univ.mp (ht ▸ e.contMDiffOn_invFun)
  refine ⟨e,hs,ht,he,hei,hm,?_,ha,hform⟩
  intro y
  have hy : y ∈ e.target := by rw [ht]; exact mem_univ y
  exact (hm (e.symm y)).symm.trans (congrArg ν (e.right_inv hy))

/-- The actual connectedness assumptions can be phrased in the
two literal book readouts with the identical source fibers.
The resulting equivalence still preserves the original native
moment maps and original symplectic forms. -/
theorem raw_original_two_book_fibers_comparison
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) = Q)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) = Q)
    (hc₀ : ∀ η ∈ Q, IsPreconnected ((actualOriginalActiveFaceMoment μ) ⁻¹' ({η} : Set W)))
    (hc₁ : ∀ η ∈ Q, IsPreconnected ((actualOriginalActiveFaceMoment ν) ⁻¹' ({η} : Set W)))
    (hVertices : ∀ v ∈ Set.extremePoints ℝ Q, ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧ (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  have hConn₀ : ∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set V)) := by
    rintro η ⟨x,rfl⟩
    have hF := actualFiniteBookReadout_fiber_eq_original μ (μ x)
    rw [← actualFiniteBookReadout_eq_nativePeriodEquiv μ x] at hF
    exact hF ▸ hc₀ _ (hImage₀ ▸ mem_range_self x)
  have hConn₁ : ∀ η ∈ range ν, IsPreconnected (ν ⁻¹' ({η} : Set V)) := by
    rintro η ⟨y,rfl⟩
    have hF := actualFiniteBookReadout_fiber_eq_original ν (ν y)
    rw [← actualFiniteBookReadout_eq_nativePeriodEquiv ν y] at hF
    exact hF ▸ hc₁ _ (hImage₁ ▸ mem_range_self y)
  exact exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks ψ Ω μ hψ hμ hEff₀ hDim₀
    φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁ hConn₀ hConn₁ hVertices

#print axioms raw_original_attained_strict_inward_ray
#print axioms raw_original_two_unmarked_comparison_and_inverse
#print axioms raw_original_two_book_fibers_comparison
end CannasHarness.RawActualOriginalUnmarkedBookVertexGlobalComparison
