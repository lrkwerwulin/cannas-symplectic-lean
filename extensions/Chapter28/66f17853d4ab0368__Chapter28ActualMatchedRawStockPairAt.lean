import CannasHarness.Chapter28ActualRawMarkedTubeComparison
import CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualOriginalAffineChartFromRawTube
open CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Paired raw marked tubes of the SAME original torus, at a true
common attained value. The target tube is centered on the specified
original point. Both keep their raw normalized-free and complex
center pairings; neither a signed affine chart nor a local comparison
map is supplied. The common integral mark is an explicit input. -/
inductive ActualMatchedRawStockPairAt
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V) : P → Prop where
  | ofTubes {I J Y₀ Y₁ : Type} [Fintype I] [Fintype J] [DecidableEq I]
      [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
      [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [FiniteDimensional ℝ Y₁]
      (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
      (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
      (H : Subgroup G) (χ : H ≃* (I → Circle))
      (hMark : ∀ t : I → Circle, (χ.symm t).val =
        integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
      (A₀ : ActualRawMarkedStockTube (Y:=Y₀) B R ψ Ω)
      (A₁ : ActualRawMarkedStockTube (Y:=Y₁) B R φ ζ)
      (hSame : μ (A₀.chart (1,0)) = ν (A₁.chart (1,0))) :
      ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν (A₁.chart (1,0))

/-- The witness on the source really attains the original target
value. This uses the actual equality of the two centered moments. -/
theorem ActualMatchedRawStockPairAt.targetValueAttainedOnSource
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    {y : P} (h : ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y) :
    ν y ∈ range μ := by
  cases h with
  | ofTubes _ _ _ _ _ _ A₀ _ hSame => exact ⟨A₀.chart (1,0),hSame⟩


/-- Derive the actual unit centered chart from the target's raw
signed pairings and genuine original Hamiltonian data. The center
is exactly the given target point, not a representative at an
unidentified value. -/
theorem ActualMatchedRawStockPairAt.normalizedTargetCenter
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    {y : P} (h : ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y) :
    ActualNativeUnitStockCenter φ ν y := by
  cases h with
  | ofTubes B R hR H χ hMark _ A₁ _ =>
    obtain ⟨_,_,_,A,_,_,hAxis⟩ := exists_actualOriginalStockAffineChartFromRawTube
      φ ζ hφ ν hν B R hR H χ hMark A₁.chart A₁.axis A₁.equivariant A₁.freePairing A₁.signed_free A₁.positive_complex
    have hE := hAxis 1
    exact hE ▸ ActualNativeUnitStockCenter.ofChart B R hR H χ hMark A

#print axioms ActualMatchedRawStockPairAt.targetValueAttainedOnSource
#print axioms ActualMatchedRawStockPairAt.normalizedTargetCenter
end CannasHarness.Chapter28ActualMatchedRawStockPairAt
