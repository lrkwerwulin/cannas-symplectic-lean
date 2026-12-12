import CannasHarness.Chapter28ActualOriginalPrimitiveCoordinateSupport
import CannasHarness.Chapter28ActualStockActiveLineFromNativeMax

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalIntegralClockSupport
open Function Set Filter Topology Module BigOperators
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter28ActualOriginalPrimitiveCoordinateSupport

variable {I J K N M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
variable {H:Subgroup (N→Circle)} {χ:H≃*(I→Circle)} {φ:K→H→ₜ*Circle} {A:Matrix K I ℤ}
local notation "D₁" => CircleProductModel (Fin 1)
local notation "I₁" => 𝓘(ℝ,D₁)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductLieGroup N
local instance scalarAtlas : ChartedSpace D₁ (Fin 1→Circle) := standardCircleProductChartedSpace (Fin 1)
local instance scalarLie : LieGroup I₁ ∞ (Fin 1→Circle) := standardCircleProductLieGroup (Fin 1)


/-- The exact normalized restricted stock action has the signed
integral criterion, with neither absolute values nor rescaling. -/
theorem actualOriginalPrimitiveIntegralClockSupport_iff_nonnegative
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A)
    (μ:M→Dɢ→L[ℝ]ℝ) (p:M) (u:K→ℤ)
    (hGlobal:∀k:K,∀q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))≤
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)))
    (hAxis:∀k:K,∃q:M,μ q (actualMarkedAmbientCircleVelocity C (L.primitive k))<
      μ p (actualMarkedAmbientCircleVelocity C (L.primitive k)) ∧
      ∀j:K,j≠k→μ q (actualMarkedAmbientCircleVelocity C (L.primitive j))=
        μ p (actualMarkedAmbientCircleVelocity C (L.primitive j))) :
    let A₁ := actualOriginalPrimitiveAmbientIntegral C L.lattice u
    (∀q:M,restrictedMoment (D':=D₁) μ (actualStockIntegerCircle A₁) q actualStockCirclePeriodGenerator≤
      restrictedMoment (D':=D₁) μ (actualStockIntegerCircle A₁) p actualStockCirclePeriodGenerator)
      ↔∀k:K,0≤u k := by
  dsimp only
  have h := actualOriginalPrimitiveRealSupport_iff_nonnegative (H:=H) (χ:=χ) (φ:=φ) (A:=A) C L μ p (realIntegerLatticePoint u)
    hGlobal hAxis
  rw [actualOriginalPrimitiveAmbientReal_integral] at h
  have h' : (∀q:M,
      restrictedMoment (D':=D₁) μ (actualStockIntegerCircle (actualOriginalPrimitiveAmbientIntegral C L.lattice u))
        q actualStockCirclePeriodGenerator≤
      restrictedMoment (D':=D₁) μ (actualStockIntegerCircle (actualOriginalPrimitiveAmbientIntegral C L.lattice u))
        p actualStockCirclePeriodGenerator)↔∀k:K,(0:ℝ)≤(u k:ℝ) := by
    simpa only [actualStockIntegerRestrictedMoment_eval,actualStockMarkedMomentCovector,
      actualOriginalActiveFaceMoment,realIntegerLatticePoint] using h
  rw [h']
  constructor <;> intro h k
  · exact_mod_cast h k
  · exact_mod_cast h k

#print axioms actualOriginalPrimitiveIntegralClockSupport_iff_nonnegative
end CannasHarness.Chapter28ActualOriginalIntegralClockSupport
