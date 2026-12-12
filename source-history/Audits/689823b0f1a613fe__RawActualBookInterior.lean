import CannasHarness.Chapter29ActualInteriorMomentSection
import CannasHarness.Chapter29ActualCanonicalInteriorFree
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff
namespace RawActualBookInterior
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalInteriorFree
open CannasHarness.Chapter29ActualInteriorMomentSection
open CannasHarness.Chapter29FixedStockIntrinsicStabilizer
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

local notation "C0" => (D→L[ℝ]ℝ)
local notation "U0" => (⟨interior P,isOpen_interior⟩ : Opens C0)
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "T" => (Fin m→Circle)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts


/-- At any true interior original covector, use the literal original
square-root lift. Its quotient point is actually regular and the
original marked torus orbit through it is free. -/
theorem raw_actual_interior_orbit_regular_and_free (p : U0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := actFixed
    ∃ y : Q0,muQ y=p.val ∧
      Surjective (mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,C0) muQ y : HQ→L[ℝ]C0) ∧
      Injective (fun t : T↦t•y) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := actFixed
  let y := actualInteriorMomentSection Gamma normal bounds Z0 P S p
  have hy : muQ y=p.val := actualInteriorMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts p
  have hInt : muQ y∈interior P := by rw [hy];exact p.property
  exact ⟨y,hy,actualInteriorMomentSection_native_submersion Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts p,
    actualCanonicalBookInterior_orbit_map_injective Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts y hInt⟩

end RawActualBookInterior

#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorSqrtLevelSection
#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorSqrtLevelSection_contMDiff
#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorMomentSection
#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorMomentSection_contMDiff
#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorMomentSection_rightInverse
#print axioms CannasHarness.Chapter29ActualInteriorMomentSection.actualInteriorMomentSection_native_submersion
#print axioms CannasHarness.Chapter29ActualCanonicalInteriorFree.actualCanonicalBookInterior_orbit_map_injective
#print axioms RawActualBookInterior.raw_actual_interior_orbit_regular_and_free
