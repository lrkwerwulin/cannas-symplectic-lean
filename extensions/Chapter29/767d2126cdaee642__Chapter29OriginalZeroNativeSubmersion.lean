import CannasHarness.Chapter29PrincipalNativeSections
import CannasHarness.Chapter29OriginalZeroOrbitQuotient

/-! Genuine local smooth sections and actual projection differentials
for the ORIGINAL arbitrary-dimensional toric zero-level quotient,
using its EXACT already constructed native atlas and literal map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29PrincipalNativeSections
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

/-- Constructed smooth local section through EACH original level point;
its domain is a genuine quotient-open neighborhood of that fiber. -/
theorem actualOriginalZero_local_section_through (z : Z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧pi0 z∈U∧∃s : Q0→Z,
      ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U∧s (pi0 z)=z∧
      ∀b∈U,pi0 (s b)=b := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact principal_local_section_through
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) z

/-- EVERY original quotient point has a genuine smooth local section,
without choosing or assuming a section as part of the input. -/
theorem actualOriginalZero_local_section_at (b : Q0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧b∈U∧∃s : Q0→Z,
      ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U∧∀c∈U,pi0 (s c)=c := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  rcases actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S b with ⟨z,hz⟩
  rcases actualOriginalZero_local_section_through Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z with ⟨U,hU,hzU,s,hs,_hss,hsPi⟩
  exact ⟨U,hU,hz ▸ hzU,s,hs,hsPi⟩

/-- A true native continuous linear right inverse for d(pi) at each
actual level point, in the exact SAME level/quotient atlases. -/
theorem actualOriginalZero_projection_mfderiv_rightInverse (z : Z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃L : TangentSpace 𝓘(ℝ,HQ) (pi0 z)→L[ℝ]TangentSpace 𝓘(ℝ,HZ) z,
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z).comp L=ContinuousLinearMap.id ℝ _ := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact principal_projection_mfderiv_rightInverse
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) z

/-- Literal native projection derivative is surjective EVERYWHERE,
not an abstract quotient tangent vector or a supplied submersion. -/
theorem actualOriginalZero_projection_mfderiv_surjective (z : Z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Function.Surjective (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact principal_projection_mfderiv_surjective
    (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) z

end CannasHarness.Chapter29OriginalZeroNativeSubmersion
