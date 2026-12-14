import CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualOriginalBookMarksGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualOriginalBookMarksMatchedTubes
open CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison

variable {F E E' M P : Type}
local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

/-- Equality and dimension are read in the real full physical
moment space, not guessed from two nominally equal book images. -/
theorem raw_rankThree_bookFiniteImage_recovers_nativeRanges
    (μ : M → V) (ν : P → V)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hμ : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hν : range (actualOriginalActiveFaceMoment ν) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hi : (interior (finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)).Nonempty) :
    range μ = range ν ∧ Convex ℝ (range ν) ∧ (interior (range ν)).Nonempty :=
  ⟨actualNativeMomentRange_eq_of_same_bookRange μ ν _ hμ hν,
    actualNativeMomentRange_convex_and_interior_of_bookImage ν _ hν
      (actualBookFiniteHalfspace_convex _ bound rows) hi⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- At one attained common value, independently marked full
stabilizers become the same literal subgroup. The two true raw
tubes are produced, not assumed. -/
theorem raw_rankThree_local_independentInitialMarks_produceMatchedTubes
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1) (hDim₀ : finrank ℝ E = 6)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1) (hDim₁ : finrank ℝ E' = 6)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (p : M) (q : P) (hCenter : μ p = ν q)
    (hConn₀ : IsPreconnected (μ ⁻¹' ({μ p} : Set V)))
    (hConn₁ : IsPreconnected (ν ⁻¹' ({ν q} : Set V)))
    (hMark₀ : ActualInitialFullStockMark ψ p) (hMark₁ : ActualInitialFullStockMark φ q)
    (hAct : ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p)) :
    ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν q ∧ ψ.stabilizer p = φ.stabilizer q :=
  actualOriginalBookMarks_produceMatchedRawStockPair ψ Ω μ hψ hμ hEff₀
    (by simpa only [Fintype.card_fin] using hDim₀) φ ζ ν hφ hν hEff₁
    (by simpa only [Fintype.card_fin] using hDim₁) normals bound rows hImage₀ hImage₁ p q hCenter
    hConn₀ hConn₁ hMark₀ hMark₁ hAct

/-- Original rank-three compact effective data and the precise
remaining marking assumptions, with full native inverse and
pullback. There are no all-point raw tubes, normalized charts,
or local comparison data in the inputs. -/
theorem raw_rankThree_global_from_only_book_and_initialMarks
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1) (hDim₀ : finrank ℝ E = 6)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1) (hDim₁ : finrank ℝ E' = 6)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hi : (interior (finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)).Nonempty)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V)))
    (hMark₀ : ∀ p : M, ActualInitialFullStockMark ψ p)
    (hMark₁ : ∀ q : P, ActualInitialFullStockMark φ q)
    (hActive : ∀ v ∈ finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, (∀ x : M, e.symm (e x) = x ∧ ν (e x) = μ x) ∧
        (∀ y : P, e (e.symm y) = y) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨hEq,hStab,e,hS,hT,hm,hEqv,hForm⟩ := exists_actualNativeFullComparison_ofIndependentOriginalBookMarks
    ψ Ω μ hψ hμ hEff₀ (by simpa only [Fintype.card_fin] using hDim₀)
    φ ζ ν hφ hν hEff₁ (by simpa only [Fintype.card_fin] using hDim₁)
    normals bound rows hImage₀ hImage₁ hi hConn₀ hConn₁ hMark₀ hMark₁ hActive
  exact ⟨hEq,hStab,e,fun x ↦ ⟨e.left_inv (hS.symm ▸ mem_univ x),hm x⟩,
    (fun y ↦ e.right_inv (hT.symm ▸ mem_univ y)),hEqv,hForm⟩

#print axioms raw_rankThree_bookFiniteImage_recovers_nativeRanges
#print axioms raw_rankThree_local_independentInitialMarks_produceMatchedTubes
#print axioms raw_rankThree_global_from_only_book_and_initialMarks
end RawActualOriginalBookMarksGlobalComparison
