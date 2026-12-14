import CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct

namespace RawActualFacetVertexOpenOrbitWindow
variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (D : FacetVertexIntegralDual A v)
local notation "H" => (facetPhaseNormal A).ker
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "W" => ↥(facetVertexRadialBase A v hv D)
local notation "Win" => ↥(facetVertexLevelWindow A v)
local notation "S" => facetVertexPositiveSection A v hv D
local notation "Q" => facetVertexAffineCovector A v hv D
local notation "Gg" => facetVertexWindowGauge A v D
local notation "Cut" => facetVertexWindowCut A v hv D
local notation "E" => facetVertexWindowOrbitHomeomorph A v hv D
local notation "Z" => facetLevel A

theorem exactRealNormalBasis (j : J) :
    facetVertexOriginalRealBasis A v hv D j = realRow (A.rows j.val.val) :=
  facetVertexOriginalRealBasis_col A v hv D j

theorem physicalAffineReadout (x : J → ℂ) (j : J) :
    Q x (realRow (A.rows j.val.val)) = A.bounds j.val.val - Complex.normSq (x j) / 2 :=
  facetVertexAffineCovector_active A v hv D x j

theorem actualOpenBases :
    IsOpen (facetVertexRadialBase A v hv D) ∧ IsOpen (facetVertexLevelWindow A v) :=
  ⟨facetVertexRadialBase_isOpen A v hv D,facetVertexLevelWindow_isOpen A v⟩

theorem originalWholeLevelCovered (hP : IsCompact P) (z : Z) :
    ∃ w ∈ P.extremePoints ℝ, z ∈ facetVertexLevelWindow A w :=
  facetVertexLevelWindow_cover A hP z

theorem actualSectionPositiveAndExactLevel (x : W) (j : J₀) :
    facetAffineKernelLevel A (S x).val.val ∧
      0 < ((S x).val.val j.val).re ∧ ((S x).val.val j.val).im = 0 := by
  have he : (S x).val.val j.val = (facetVertexInactiveRadius A v hv D x.val j : ℂ) :=
    facetVertexRadialTuple_inactive A v hv D x.val j
  refine ⟨(S x).val.property,?_⟩
  rw [he,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨facetVertexInactiveRadius_pos A v hv D x j,rfl⟩

theorem actualProductReadout (z : Win) : E z = (Gg z,Cut z) := rfl

theorem actualProductInverse (g : H) (x : W) :
    ((E).symm (g,x)).val = facetLevelRotation A g.val (S x).val := rfl

theorem actualProductContinuousBothWays : Continuous E ∧ Continuous (E).symm :=
  ⟨(E).continuous,(E).symm.continuous⟩

theorem soundAndCompleteOriginalOrbitFiber (x y : Win) :
    Cut x = Cut y ↔ (facetOrbitRel A).r x.val y.val :=
  facetVertexWindowCut_eq_iff_originalOrbit A v hv D x y

theorem actualOpenSurjectiveWindowProjection : IsOpenMap Cut ∧ Surjective Cut :=
  ⟨facetVertexWindowCut_isOpenMap A v hv D,facetVertexWindowCut_surj A v hv D⟩

#print axioms exactRealNormalBasis
#print axioms physicalAffineReadout
#print axioms actualOpenBases
#print axioms originalWholeLevelCovered
#print axioms actualSectionPositiveAndExactLevel
#print axioms actualProductReadout
#print axioms actualProductInverse
#print axioms actualProductContinuousBothWays
#print axioms soundAndCompleteOriginalOrbitFiber
#print axioms actualOpenSurjectiveWindowProjection
end RawActualFacetVertexOpenOrbitWindow
