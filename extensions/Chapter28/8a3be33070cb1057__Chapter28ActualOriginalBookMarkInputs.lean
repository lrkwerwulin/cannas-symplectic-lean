import CannasHarness.Chapter28ActualOriginalLiteralBookRawTube

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer

variable {N F I E M : Type} [Fintype N] [Fintype I]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

/-- The real columns are derived from an honest ambient integral
basis. They are not a second independent marking parameter. -/
def actualBookRealification (B : Basis I ℤ (N → ℤ)) : Basis I ℝ (N → ℝ) :=
  (Pi.basisFun ℝ I).map (actualIntegralCoordinateRealEquiv B.equivFun.symm)

theorem actualBookRealification_column (B : Basis I ℤ (N → ℤ)) (i : I) :
    actualBookRealification B i = realIntegerLatticePoint (B i) := by
  classical
  change actualIntegralCoordinateRealEquiv B.equivFun.symm (Pi.basisFun ℝ I i) = _
  rw [actualIntegralCoordinateRealEquiv_apply,←actualIntegralUnitBasis_realification,
    actualIntegralCoordinateRealExtension_cast]
  have h : B.equivFun.symm (Pi.basisFun ℤ I i) = B i := by
    apply B.equivFun.injective
    rw [B.equivFun.apply_symm_apply]
    funext j
    rw [B.equivFun_self]
    by_cases h : i = j <;> simp [Pi.basisFun_apply,h,eq_comm]
  exact congrArg realIntegerLatticePoint h

/-- Only the integral basis and indexing of every literal active
book inequality at the actual value are supplied. The signs are
the outward normals for the specified ≤ presentation. -/
inductive ActualBookActiveIntegralMarkAt
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F) (v : Q) : Prop where
  | ofBasis {I₀ J₀ : Type} [Fintype I₀] [Fintype J₀] [DecidableEq I₀]
      (B : Basis (I₀ ⊕ J₀) ℤ (N → ℤ)) (idx : I₀ → F)
      (hIdx : ∀ i, idx i ∈ rows) (hRow : ∀ i, B (Sum.inl i) = normals (idx i))
      (hActive : ∀ i, v (realIntegerLatticePoint (normals (idx i))) = bound (idx i))
      (hCover : ∀ f ∈ rows, v (realIntegerLatticePoint (normals f)) = bound f → f ∈ range idx) :
      ActualBookActiveIntegralMarkAt normals bound rows v

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- An initial full stabilizer marking on one actual original
system. It is independent of the other system and of the
designated book-active columns. The whole embedded group,
not just its Lie algebra or identity component, is marked. -/
inductive ActualInitialFullStockMark (ψ : SmoothAction D G E M) (p : M) : Prop where
  | ofMark {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀]
      (C : Basis (I₀ ⊕ J₀) ℤ (N → ℤ)) (χ : ψ.stabilizer p ≃* (I₀ → Circle))
      (hMark : ∀ t : I₀ → Circle, (χ.symm t).val = actualMarkedActiveDiskMonomial C t) :
      ActualInitialFullStockMark ψ p

#print axioms actualBookRealification_column
end CannasHarness.Chapter28ActualOriginalBookMarkInputs
