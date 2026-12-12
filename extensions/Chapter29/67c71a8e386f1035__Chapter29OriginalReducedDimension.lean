import CannasHarness.Chapter29OriginalResidualMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalReducedDimension
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


open CannasHarness.Chapter29OriginalResidualMoment

local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)

include h0 hCompact hq hPrim hCharts

/-- Actual rank-nullity in the ORIGINAL real normal map. -/
theorem actualOriginalNormalKernel_dimension :
    n+Module.finrank ℝ K0=Fintype.card S.indices := by
  let B := actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hD : Module.finrank ℝ D=n := by simpa using Module.finrank_eq_card_basis B
  have h := (actualOriginalRealNormalMap Gamma normal S.indices).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (actualOriginalRealNormalMap_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts),finrank_top,hD,Module.finrank_pi] at h
  exact h

/-- The EXISTING zero-level atlas has real dimension d+n, where d is
the literal selected-coordinate count. No assumed dimension formula. -/
theorem actualOriginalZeroLevel_dimension :
    Module.finrank ℝ HZ=Fintype.card S.indices+n := by
  have hK := actualOriginalNormalKernel_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hC : Module.finrank ℝ ℂ=2 := by simp
  have hA : Module.finrank ℝ (S.indices→ℂ)=2*Fintype.card S.indices := by
    simp only [Module.finrank_pi_fintype,hC,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    omega
  simp only [ActualKernelLevelModel,Module.finrank_fin_fun,actualKernelLevelModelDimension,hA]
  omega

/-- The SAME already constructed original orbit quotient manifold
has REAL DIMENSION2n, now proved rather than suggested by notation. -/
theorem actualOriginalZeroQuotient_dimension : Module.finrank ℝ HQ=2*n := by
  have hK := actualOriginalNormalKernel_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hZ := actualOriginalZeroLevel_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hN := actualOriginalNativeLie_finrank Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  rw [finrank_euclideanSpace_fin,hZ,←hN]
  omega

/-- Literal native tangent spaces of the SAME original quotient have
that dimension at EVERY point, not just along a regular torus locus. -/
theorem actualOriginalZeroQuotient_tangent_dimension (b : Q0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Module.finrank ℝ (TangentSpace 𝓘(ℝ,HQ) b)=2*n :=
  actualOriginalZeroQuotient_dimension Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

end CannasHarness.Chapter29OriginalReducedDimension
