import CannasHarness.Chapter28ActualOriginalBookMarkInputs
import CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
import CannasHarness.Chapter28ActualMatchedRawStockPairAt

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalBookMarksMatchedTubes
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalLiteralBookRawTube
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualMatchedRawStockPairAt

variable {N F : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

private theorem activeBookMonomial_range_eq_subgroup {I J : Type} [Fintype I]
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (H : Subgroup G) (χ : H ≃* (I → Circle))
    (hh : ∀ t : I → Circle, (χ.symm t).val = actualMarkedActiveDiskMonomial B t) :
    range (actualMarkedActiveDiskMonomial B) = (H : Set G) := by
  ext g
  constructor
  · rintro ⟨t,rfl⟩
    rw [←hh t]
    exact (χ.symm t).property
  · intro hg
    refine ⟨χ ⟨g,hg⟩,?_⟩
    rw [←hh,χ.symm_apply_apply]

variable {E E' M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- No raw tube is supplied: construct each one on its actual
original compact Hamiltonian system. Their initial full marks
may be unrelated. The genuine common book-active basis turns
their resulting phase parametrizations into the same embedded
full stabilizer of the original torus. -/
theorem actualOriginalBookMarks_produceMatchedRawStockPair
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1)
    (hDim₀ : finrank ℝ E = 2*Fintype.card N)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1)
    (hDim₁ : finrank ℝ E' = 2*Fintype.card N)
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
    ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν q ∧ ψ.stabilizer p = φ.stabilizer q := by
  let W := finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows
  have hW : Convex ℝ W := actualBookFiniteHalfspace_convex _ bound rows
  have hCv₀ : Convex ℝ (range μ) := (actualNativeMomentRange_eq_bookPreimage μ W hImage₀).symm ▸
    hW.linear_preimage (actualNativeToBookFaceMomentEquiv N).toLinearMap
  have hCv₁ : Convex ℝ (range ν) := (actualNativeMomentRange_eq_bookPreimage ν W hImage₁).symm ▸
    hW.linear_preimage (actualNativeToBookFaceMomentEquiv N).toLinearMap
  have hFace : actualOriginalActiveFaceMoment μ p = actualOriginalActiveFaceMoment ν q :=
    congrArg (fun ℓ : V ↦ ℓ.comp (Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExponentialJet (K:=N))) hCenter
  cases hMark₀ with
  | ofMark C₀ χ₀ hC₀ =>
    cases hMark₁ with
    | ofMark C₁ χ₁ hC₁ =>
      cases hAct with
      | ofBasis B idx hIdx hRow hEq hCov =>
        let R := actualBookRealification B
        have hR := fun i ↦ (actualBookRealification_column B i).symm
        have hRow' := fun i ↦ (actualBookRealification_column B (Sum.inl i)).trans
          (congrArg realIntegerLatticePoint (hRow i))
        have hActive₁ : ∀ i, actualOriginalActiveFaceMoment ν q
            (realIntegerLatticePoint (normals (idx i))) = bound (idx i) := by
          rw [←hFace]
          exact hEq
        have hCover₁ : ∀ f ∈ rows, actualOriginalActiveFaceMoment ν q
            (realIntegerLatticePoint (normals f)) = bound f → f ∈ range idx := by
          rw [←hFace]
          exact hCov
        obtain ⟨_,χ₀',A₀,hC₀',hp,_,_⟩ :=
          exists_actualOriginalLiteralBookRawTube ψ p C₀ χ₀ hC₀ Ω μ hψ hμ hEff₀ hDim₀ hCv₀ hConn₀
            (fun f ↦ realIntegerLatticePoint (normals f)) bound rows idx B R hR
            hImage₀ hIdx hRow' hEq hCov
        obtain ⟨_,χ₁',A₁,hC₁',hq,_,_⟩ :=
          exists_actualOriginalLiteralBookRawTube φ q C₁ χ₁ hC₁ ζ ν hφ hν hEff₁ hDim₁ hCv₁ hConn₁
            (fun f ↦ realIntegerLatticePoint (normals f)) bound rows idx B R hR
            hImage₁ hIdx hRow' hActive₁ hCover₁
        have hm : μ (A₀.chart (1,0)) = ν (A₁.chart (1,0)) := by rw [hp,hq,hCenter]
        refine ⟨hq ▸ ActualMatchedRawStockPairAt.ofTubes B R hR (ψ.stabilizer p) χ₀' hC₀' A₀ A₁ hm,?_⟩
        apply SetLike.coe_injective
        exact (activeBookMonomial_range_eq_subgroup B (ψ.stabilizer p) χ₀' hC₀').symm.trans
          (activeBookMonomial_range_eq_subgroup B (φ.stabilizer q) χ₁' hC₁')

#print axioms actualOriginalBookMarks_produceMatchedRawStockPair
end CannasHarness.Chapter28ActualOriginalBookMarksMatchedTubes
