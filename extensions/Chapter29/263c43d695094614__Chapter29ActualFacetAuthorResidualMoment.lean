import CannasHarness.Chapter29ActualFacetAuthorResidualTorus
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorResidualMoment
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29ActualFacetAuthorResidualTorus

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)
local notation "T" => (K → Circle)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "W" => facetAuthorLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "πw" => facetAuthorOrbitProjection A
local notation "πz" => facetActualOrbitProject A
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Iv" => 𝓘(ℝ,V)
local notation "μZ" => facetActualResidualMoment A hP

/-- The physical covector is not rescaled by the original change of
ambient coordinates: only the representative radii are rescaled. -/
def facetAuthorResidualMoment : QW → V := μZ ∘ FQ

local notation "μW" => facetAuthorResidualMoment A hP

theorem facetAuthorResidualMoment_project_graph (w : W) :
    facetAuthorFeasibleCovectorGraph A w.val (μW (πw w)) := by
  apply (facetAuthorFeasibleCovectorGraph_iff_normalized A w.val _).2
  change facetFeasibleCovectorGraph A (L w).val (μZ (FQ (πw w)))
  have hp : FQ (πw w) = πz (L w) := facetAuthorQuotientHomeomorph_mk A w
  rw [hp]
  exact facetActualResidualMoment_project_graph A hP (L w)

/-- Literal author-coordinate signed affine moment at every actual
zero-level representative and every retained original facet. -/
theorem facetAuthorResidualMoment_project_row (w : W) (i : ↥A.indices) :
    μW (πw w) (realRow (A.rows i.val)) = A.bounds i.val - Real.pi * Complex.normSq (w.val i) := by
  change μZ (FQ (πw w)) (realRow (A.rows i.val)) = facetAuthorMomentCoordinate A w.val i
  have hp : FQ (πw w) = πz (L w) := facetAuthorQuotientHomeomorph_mk A w
  rw [hp,facetActualResidualMoment_project_row,facetAuthorMomentCoordinate_eq_normalized]
  exact congrArg (fun z : ↥A.indices → ℂ ↦ A.bounds i.val - Complex.normSq (z i) / 2) (facetAuthorLevelHomeomorph_val A w)

theorem facetAuthorResidualMoment_project_realNormal (w : W) (a : ↥A.indices → ℝ) :
    μW (πw w) (facetRealNormalLinear A a) = facetAuthorAffineValue A w.val a := by
  change μZ (FQ (πw w)) _ = _
  have hp : FQ (πw w) = πz (L w) := facetAuthorQuotientHomeomorph_mk A w
  rw [hp,facetActualResidualMoment_project_realNormal,facetAuthorAffineValue_eq_normalized]
  exact congrArg (fun z : ↥A.indices → ℂ ↦ facetAffineValue A z a) (facetAuthorLevelHomeomorph_val A w)

theorem facetAuthorResidualMoment_range : range μW = P := by
  have hr : range μW = range μZ := by
    ext y
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨FQ q,rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨(FQ).symm q,congrArg μZ ((FQ).apply_symm_apply q)⟩
  exact hr.trans (facetActualResidualMoment_range A hP)

theorem facetAuthorResidualMoment_mem (q : QW) : μW q ∈ P :=
  facetActualResidualMoment_mem A hP (FQ q)

/-- The signed radius values already determine the unique map on the
literal orbit quotient, rather than merely some normalized codomain. -/
theorem facetAuthorResidualMoment_unique (f : QW → V)
    (hf : ∀ (w : W) (i : ↥A.indices), f (πw w) (realRow (A.rows i.val)) =
      A.bounds i.val - Real.pi * Complex.normSq (w.val i)) :
    f = μW := by
  let f' : QZ → V := f ∘ (FQ).symm
  have hf' (z : facetLevel A) (i : ↥A.indices) :
      f' (πz z) (realRow (A.rows i.val)) = A.bounds i.val - Complex.normSq (z.val i) / 2 := by
    change f ((FQ).symm (πz z)) (realRow (A.rows i.val)) = _
    have hp : (FQ).symm (πz z) = πw ((L).symm z) := facetAuthorQuotientHomeomorph_symm_mk A z
    rw [hp,hf]
    change facetAuthorMomentCoordinate A (((L).symm z).val) i = _
    rw [facetAuthorMomentCoordinate_eq_normalized]
    change A.bounds i.val - Complex.normSq ((L ((L).symm z)).val i) / 2 = _
    rw [(L).apply_symm_apply]
  have he := facetActualResidualMoment_unique A hP f' hf'
  funext q
  have h := congrFun he (FQ q)
  change f ((FQ).symm (FQ q)) = μW q at h
  rwa [(FQ).symm_apply_apply] at h

variable (hInt : FacetVertexActiveIntegerReadouts A)
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "RW" => facetAuthorResidualRotation A hP hInt
local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt

theorem facetAuthorResidualMoment_contMDiff :
    letI := AQ
    ContMDiff Iq Iv ∞ μW := by
  letI := AQ
  letI := ZQ
  exact (facetActualResidualMoment_contMDiff A hP hInt).comp (DF).contMDiff

theorem facetAuthorResidualMoment_invariant (t : T) (q : QW) :
    μW (RW t q) = μW q := by
  change μZ (FQ (RW t q)) = μZ (FQ q)
  rw [facetAuthorResidualRotation_dilation,facetActualResidualMoment_invariant]

#print axioms facetAuthorResidualMoment_project_graph
#print axioms facetAuthorResidualMoment_project_row
#print axioms facetAuthorResidualMoment_project_realNormal
#print axioms facetAuthorResidualMoment_range
#print axioms facetAuthorResidualMoment_mem
#print axioms facetAuthorResidualMoment_unique
#print axioms facetAuthorResidualMoment_contMDiff
#print axioms facetAuthorResidualMoment_invariant
end CannasHarness.Chapter29ActualFacetAuthorResidualMoment
