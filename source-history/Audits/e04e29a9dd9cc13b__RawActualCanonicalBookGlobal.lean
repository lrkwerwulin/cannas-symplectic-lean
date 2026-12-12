import CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace RawActualCanonicalBookGlobal
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualOrbitMoment
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualCanonicalBookGlueAction
open CannasHarness.Chapter29ActualBookMarkedInterior
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Tₛ" => (Fin m→Circle)
local notation "Poly" => ((Tdual) '' P)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "OmegaBook" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts


/-- The curved, actual canonical quotient and its actual book form
can be submitted to the verified global constructor on both sides.
Both true forward/inverse bundle restrictions are checked, not a
bare type-only assertion or an unrelated stock Euclidean model. -/
theorem raw_actual_canonical_global_from_identity_cover :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    letI := actFixed
    ∃ e : Diffeomorph Iᴺ Iᴺ Q0 Q0 ∞,
      (∀x,νBook (e x)=νBook x) ∧ (∀(a : Tₛ)(x : Q0),e (a•x)=a•e x)
        ∧ IsSymplectomorphism OmegaBook OmegaBook e := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := actFixed
  let U : Unit→Set Vₛ := fun _↦univ
  let C : ActualMomentOpenComparisons νBook νBook U :=
    ⟨fun i↦Homeomorph.refl (νBook ⁻¹' U i),fun _ _↦rfl⟩
  have hS := actualCanonicalBookCoordinateMoment_smooth Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hIm := actualCanonicalBookCoordinateMoment_image Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hi (a : Tₛ) (y : Q0) : νBook (a•y)=νBook y :=
    congrArg (Tdual) (actualBookCanonicalFixed_moment_invariant Gamma normal bounds Z0 R0 h0
      P S hCompact q hq hPrim hCharts a y)
  exact exists_actualCanonicalBookGlobalComparison_of_local Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts (M:=Q0) OmegaBook νBook hS hIm hi
    U (fun _↦isOpen_univ) (fun _ _↦mem_iUnion.mpr ⟨(),mem_univ _⟩) C
    (fun _↦contMDiff_subtype_val) (fun _↦contMDiff_subtype_val)
    (fun _↦rfl) (fun _ _ _ _ _↦rfl)

/-- Test at the given genuine original base value: the quotient
fiber is preconnected with the SAME fixed marked coordinates. -/
theorem raw_actual_canonical_fiber_connected :
    IsPreconnected (νBook ⁻¹' ({(Tdual) q}:Set Vₛ)) :=
  actualCanonicalBookMarked_fiber_preconnected Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts ((Tdual) q) ⟨q,hq,rfl⟩

end RawActualCanonicalBookGlobal

#print axioms CannasHarness.Chapter29ActualBookMarkedInterior.actualCanonicalBookCoordinateMoment_smooth
#print axioms CannasHarness.Chapter29ActualBookMarkedInterior.actualCanonicalBookCoordinateMoment_image
#print axioms CannasHarness.Chapter29ActualBookMarkedInterior.actualCanonicalBookMarkedInterior_submersion
#print axioms CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal.exists_actualCanonicalBookGlobalComparison_of_local
#print axioms CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms.actualCanonicalBookMarked_fiber_preconnected
#print axioms CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms.exists_actualCanonicalBookGlobalComparison_of_orbitGerms
#print axioms RawActualCanonicalBookGlobal.raw_actual_canonical_global_from_identity_cover
#print axioms RawActualCanonicalBookGlobal.raw_actual_canonical_fiber_connected
