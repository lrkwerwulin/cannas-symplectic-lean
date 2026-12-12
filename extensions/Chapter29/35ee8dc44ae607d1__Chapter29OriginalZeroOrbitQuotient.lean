import CannasHarness.Chapter29OriginalKernelCompactFreeAction
import CannasHarness.Chapter23OriginalFreeCompactQuotient
import CannasHarness.Chapter29ActualKernelZeroCompact

/-! ACTUAL original zero-level orbit quotient, with its pre-existing
quotient topology. The exact checked general23.4 constructs its native
atlas, projection and principal N-bundle from original inputs.
No new slice, quotient atlas or trivialization witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23FreeCompact
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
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

/-- EXACT original orbit relation for the EXACT old SubMulAction. -/
@[reducible]
def actualOriginalZeroOrbitRel : Setoid Z :=
  letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
  MulAction.orbitRel N0 Z

/-- Original orbit quotient with its EXISTING standard quotient topology,
not a transported replacement carrier or chart-generated topology. -/
abbrev ActualOriginalZeroOrbitQuotient := Quotient (actualOriginalZeroOrbitRel Gamma normal bounds Z0 P S)

/-- Literal standard quotient projection. -/
def actualOriginalZeroQuotientProjection (z : Z) : ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S :=
  Quotient.mk _ z

theorem actualOriginalZeroQuotientProjection_surjective :
    Function.Surjective (actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S) := Quotient.mk_surjective

include hCompact in
/-- The LITERAL original level is compact from compact P, reusing the
exact prior boundedness/closedness proof. Empty P is retained. -/
theorem actualOriginalZeroLevelCompactSpace : CompactSpace Z := by
  exact isCompact_iff_compactSpace.mp
    (CannasHarness.Chapter29ActualKernelZeroCompact.actual_original_kernel_zero_isCompact
      Gamma normal bounds S.indices P hCompact S.carrier)

include hCompact in
/-- Actual original quotient topology is compact, via the LITERAL
continuous surjective quotient projection. No native atlas, chosen
q, IsFree or group compactness hypothesis is needed for this step. -/
theorem actualOriginalZeroQuotientCompactSpace : CompactSpace (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) := by
  letI := actualOriginalZeroLevelCompactSpace Gamma normal bounds P S hCompact
  have hp : Continuous (actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S) := continuous_quotient_mk'
  have hc := isCompact_range hp
  rw [Set.range_eq_univ.mpr (actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S)] at hc
  exact ⟨hc⟩

/-- Native quotient atlas constructed by the EXACT checked23.4 from
the actual compact/free jointly smooth ORIGINAL kernel action. -/
@[reducible]
def actualOriginalZeroQuotientChartedSpace :
    letI := CSN
    letI := (B0).chartedSpace
    ChartedSpace HQ (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  exact freeCompactQuotientChartedSpace psi hfree

local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Genuine native IsManifold for THAT exact constructed quotient atlas. -/
theorem actualOriginalZeroQuotientIsManifold :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsManifold 𝓘(ℝ,HQ) ∞ (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  exact freeCompactQuotientIsManifold psi hfree

/-- The LITERAL original quotient projection is native C-infinity in
the SAME constructed quotient atlas, not another orbit comparison. -/
theorem actualOriginalZeroQuotientProjection_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) ∞ (actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  exact freeCompactQuotientProjection_contMDiff psi hfree

/-- Actual smooth principal ORIGINAL N-bundle, with original orbit
fibers and true native equivariant smooth local trivializations.
All geometric existence comes from23.4, no supplied slice/trivializer. -/
theorem actualOriginalZeroQuotient_isPrincipalBundle :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsPrincipalBundle (F := HQ) psi (actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  exact freeCompactQuotient_isPrincipalBundle psi hfree

include h0 hCompact hq hPrim hCharts in
/-- Actual original quotient topology is Hausdorff, not stipulated
as part of the new atlas or a different realization. -/
theorem actualOriginalZeroQuotient_T2 :
    letI := CSN
    letI := (B0).chartedSpace
    T2Space (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  exact freeCompactQuotient_T2 psi

include h0 hCompact hq hPrim hCharts in
theorem actualOriginalZeroQuotient_secondCountable :
    letI := CSN
    letI := (B0).chartedSpace
    SecondCountableTopology (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) := by
  letI := CSN
  letI := (B0).chartedSpace
  exact freeCompactQuotient_secondCountable psi

/-- Exact quotient fibers are the ACTUAL original diagonal orbits.
This algebraic/topological identity needs NO freeness, compactness,
chosen native atlas or primitive-basis hypothesis. -/
theorem actualOriginalZeroQuotient_fibers (z : Z) :
    (actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S) ⁻¹'
      {actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S z}=
        Set.range (fun g : N0↦actualKernelZeroRotation Gamma normal bounds S.indices g.val z) := by
  ext y
  change Quotient.mk (actualOriginalZeroOrbitRel Gamma normal bounds Z0 P S) y=
    Quotient.mk (actualOriginalZeroOrbitRel Gamma normal bounds Z0 P S) z ↔ _
  rw [Quotient.eq]
  rfl

/-- Raw ORIGINAL level-point entry derives the nonempty-carrier data
internally and constructs the actual quotient atlas. It adds NO q,
compact-group, IsFree, slice or principal-bundle witness. -/
@[reducible]
def actualOriginalZeroQuotientChartedSpace_from_level (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-
      Module.finrank ℝ (CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts)))))
      (ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S) :=
  actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts

end CannasHarness.Chapter29OriginalZeroOrbitQuotient
