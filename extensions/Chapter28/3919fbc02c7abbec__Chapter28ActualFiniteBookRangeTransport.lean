import CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
namespace CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F M : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)

/-- Book period-one readout changes only the actual covector
coordinates. Its values are not a different moment map on a new
source and there is no arbitrary scale or translation. -/
theorem actualFiniteBookReadout_eq_nativePeriodEquiv (μ : M → D★) (q : M) :
    actualOriginalActiveFaceMoment μ q = actualNativeToBookFaceMomentEquiv N (μ q) :=
  (actualNativeToBookFaceMomentEquiv_apply (μ q)).symm

/-- The original native fiber and the period-one readout fiber
are literally the same subset of the original M, even for a value
not attained by μ. This transports, but does not prove,
preconnectedness. -/
theorem actualFiniteBookReadout_fiber_eq_original (μ : M → D★) (η : D★) :
    (actualOriginalActiveFaceMoment μ) ⁻¹' {actualNativeToBookFaceMomentEquiv N η} = μ ⁻¹' {η} := by
  ext q
  change actualOriginalActiveFaceMoment μ q = actualNativeToBookFaceMomentEquiv N η ↔ μ q = η
  rw [actualFiniteBookReadout_eq_nativePeriodEquiv]
  exact (actualNativeToBookFaceMomentEquiv N).injective.eq_iff

/-- The actual finite book half-space image forces honest convexity
of the original native range. In contrast to a comparison theorem
on its regular interior, this extraction does not require the
book range to have interior. -/
theorem actualOriginalMomentRange_convex_of_finiteBookReadout
    (μ : M → D★) (ν : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) = finiteHalfspacePolytope ν bound rows) :
    Convex ℝ (range μ) := by
  rw [actualNativeMomentRange_eq_bookPreimage μ _ hImage]
  exact (actualBookFiniteHalfspace_convex ν bound rows).linear_preimage
    (actualNativeToBookFaceMomentEquiv N).toLinearMap

#print axioms actualFiniteBookReadout_eq_nativePeriodEquiv
#print axioms actualFiniteBookReadout_fiber_eq_original
#print axioms actualOriginalMomentRange_convex_of_finiteBookReadout
end CannasHarness.Chapter28ActualFiniteBookRangeTransport
