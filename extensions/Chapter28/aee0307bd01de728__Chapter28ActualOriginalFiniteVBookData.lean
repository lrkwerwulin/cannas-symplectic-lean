import CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation
import CannasHarness.Chapter28ActualFiniteBookRangeTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualOriginalFiniteVBookData
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookFiniteVCompleteEdgesNativePresentation

variable {n : ℕ} {M P : Type}
local notation "K" => Fin n
local notation "D" => CircleProductModel K
local notation "V" => (D →L[ℝ] ℝ)
local notation "W" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "Label" => Z × ℝ

/-- Literal native covector equality is carried by the same exact
period-one coordinate conversion on both original moment maps. -/
theorem actualOriginalFiniteV_readoutRange_eq_of_nativeRange_eq
    (μ : M → V) (ν : P → V) (h : range μ = range ν) :
    range (actualOriginalActiveFaceMoment μ) = range (actualOriginalActiveFaceMoment ν) := by
  have hμ : actualOriginalActiveFaceMoment μ = (actualNativeToBookFaceMomentEquiv K) ∘ μ :=
    funext (actualFiniteBookReadout_eq_nativePeriodEquiv μ)
  have hν : actualOriginalActiveFaceMoment ν = (actualNativeToBookFaceMomentEquiv K) ∘ ν :=
    funext (actualFiniteBookReadout_eq_nativePeriodEquiv ν)
  rw [hμ,hν,range_comp,range_comp,h]

/-- The given complete actual integer edge incidence at each true
finite-V vertex is used pointwise. It constructs one primitive
finite half-space presentation, with actual irredundancy witnesses,
of the same hull and of both exact original readout images.
The marks refer to the actual rows of this same presentation.
No compatibility of choices between vertices is supplied. -/
theorem exists_actualOriginalFiniteV_commonBookData
    (μ : M → V) (ν : P → V) (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) = convexHull ℝ X)
    (hEdges : ∀ x ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x B len) :
    Nonempty M ∧ Nonempty P ∧
    ∃ A : ActualPrimitiveFacetPresentation K Label (convexHull ℝ X),
      let Q := finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (A.rows f)) A.bounds A.indices
      range (actualOriginalActiveFaceMoment μ) = Q ∧
      range (actualOriginalActiveFaceMoment ν) = Q ∧
      ∀ x ∈ Q.extremePoints ℝ, ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices x := by
  classical
  have hAll (x : ↥((convexHull ℝ X).extremePoints ℝ)) :
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) x.val B len :=
    hEdges x.val x.property
  choose B len hInc using hAll
  let A := actualBookFiniteV_completeEdges_nativePrimitivePresentation X hFin hNe B len hInc
  let Q := finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (A.rows f)) A.bounds A.indices
  have hC : convexHull ℝ X = Q := A.carrier
  obtain ⟨x,hx⟩ := hNe
  have hxP : x ∈ convexHull ℝ X := subset_convexHull ℝ X hx
  obtain ⟨p,_hp⟩ : x ∈ range (actualOriginalActiveFaceMoment μ) := hImage₀.symm ▸ hxP
  obtain ⟨q,_hq⟩ : x ∈ range (actualOriginalActiveFaceMoment ν) := hImage₁.symm ▸ hxP
  refine ⟨⟨p⟩,⟨q⟩,A,hImage₀.trans hC,hImage₁.trans hC,?_⟩
  have hMarks : ∀ y ∈ (convexHull ℝ X).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt A.rows A.bounds A.indices y :=
    actualBookFiniteV_completeEdges_has_nativeVertexMarks X hFin ⟨x,hx⟩ B len hInc
  intro y hy
  change y ∈ Q.extremePoints ℝ at hy
  apply hMarks y
  rwa [hC]

#print axioms actualOriginalFiniteV_readoutRange_eq_of_nativeRange_eq
#print axioms exists_actualOriginalFiniteV_commonBookData
end CannasHarness.Chapter28ActualOriginalFiniteVBookData
