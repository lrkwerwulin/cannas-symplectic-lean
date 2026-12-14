import CannasHarness.Chapter28ActualOriginalFiniteVBookData
import CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalFiniteVCompleteEdgesGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualOriginalFiniteVBookData
open CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison

variable {n : ℕ} {E E' M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "K" => Fin n
local notation "D" => CircleProductModel K
local notation "G" => (K → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "W" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace K
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold K

/-- Conditional uniqueness on the original two Hamiltonian actions
from the same finite-V carrier and the author-style complete
integral list of actual incident edges, taken pointwise at every
genuine extreme vertex. The finite H presentation and the book
vertex marks are both constructed, not supplied. The attained
vector-fiber preconnectedness on each original system remains a
separate visible assumption. -/
theorem exists_actualNativeFullComparison_ofOriginalFiniteVCompleteEdges
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1)
    (hDim₀ : finrank ℝ E = 2*n)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1)
    (hDim₁ : finrank ℝ E' = 2*n)
    (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) = convexHull ℝ X)
    (hEdges : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x B len)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨hM,_hP,A,hA₀,hA₁,hVertices⟩ :=
    exists_actualOriginalFiniteV_commonBookData μ ν X hFin hNe hImage₀ hImage₁ hEdges
  letI : Nonempty M := hM
  have hd₀ : finrank ℝ E = 2 * Fintype.card K := by simpa only [Fintype.card_fin] using hDim₀
  have hd₁ : finrank ℝ E' = 2 * Fintype.card K := by simpa only [Fintype.card_fin] using hDim₁
  exact exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks ψ Ω μ hψ hμ hEff₀ hd₀
    φ ζ ν hφ hν hEff₁ hd₁ A.rows A.bounds A.indices hA₀ hA₁ hConn₀ hConn₁ hVertices

/-- Equivalent input phrased by equality of the *original native*
moment images and one identified finite-V image. The second book
image is derived through the actual common period-one map, not
an arbitrary equivalence of two realizations of the carrier. -/
theorem exists_actualNativeFullComparison_ofSameOriginalMomentImageFiniteVEdges
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1)
    (hDim₀ : finrank ℝ E = 2*n)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1)
    (hDim₁ : finrank ℝ E' = 2*n)
    (hSame : range μ = range ν)
    (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hImage : range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X)
    (hEdges : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x B len)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  have hImage₁ := (actualOriginalFiniteV_readoutRange_eq_of_nativeRange_eq μ ν hSame).symm.trans hImage
  exact (exists_actualNativeFullComparison_ofOriginalFiniteVCompleteEdges ψ Ω μ hψ hμ hEff₀ hDim₀
    φ ζ ν hφ hν hEff₁ hDim₁ X hFin hNe hImage hImage₁ hEdges hConn₀ hConn₁).2

#print axioms exists_actualNativeFullComparison_ofOriginalFiniteVCompleteEdges
#print axioms exists_actualNativeFullComparison_ofSameOriginalMomentImageFiniteVEdges
end CannasHarness.Chapter28ActualOriginalFiniteVCompleteEdgesGlobalComparison
