import CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Mark" => FacetQuotientVertexMark A
local notation "π" => facetActualOrbitProject A
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)

section Marked

local notation "Lv(" p ")" => facetQuotientLevelOpens A p
local notation "Ov(" p ")" => facetQuotientChartOpens A p
local notation "Pr(" p ")" => facetQuotientProjectedLevelWindowPoint A p
local notation "S(" p ")" => facetQuotientPointedSection A p

/-- A total representative of the actual section germ. Its fallback
value is the given original level point and has no role on the window. -/
def facetQuotientPointedSectionGerm (m : Mark) (z : Lv(m)) (x : Q) : Z := by
  classical
  exact if hx : x ∈ Ov(m) then S(m) z ⟨x,hx⟩ else z.val

local notation "Germ(" p ")" => facetQuotientPointedSectionGerm A p

theorem facetQuotientPointedSectionGerm_apply (m : Mark) (z : Lv(m)) {x : Q} (hx : x ∈ Ov(m)) :
    Germ(m) z x = S(m) z ⟨x,hx⟩ := by
  classical
  simp [facetQuotientPointedSectionGerm,hx]

theorem facetQuotientPointedSectionGerm_center (m : Mark) (z : Lv(m)) : Germ(m) z (π z.val) = z.val := by
  exact (facetQuotientPointedSectionGerm_apply A m z (Pr(m) z).property).trans
    (facetQuotientPointedSection_at_projected A m z)

theorem facetQuotientPointedSectionGerm_project_eventually (m : Mark) (z : Lv(m)) :
    π ∘ Germ(m) z =ᶠ[𝓝 (π z.val)] (id : Q → Q) := by
  filter_upwards [(Ov(m)).isOpen.mem_nhds (Pr(m) z).property] with x hx
  change π (Germ(m) z x) = x
  rw [facetQuotientPointedSectionGerm_apply A m z hx]
  exact facetQuotientPointedSection_project A m z ⟨x,hx⟩

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt

theorem facetQuotientPointedSectionGerm_contMDiffAt (m : Mark) (z : Lv(m)) :
    letI := ZA
    letI := QA
    ContMDiffAt Iq Iz ∞ (Germ(m) z) (π z.val) := by
  letI := ZA
  letI := QA
  have he : (fun x : Ov(m) ↦ Germ(m) z x.val) = S(m) z := funext fun x ↦
    facetQuotientPointedSectionGerm_apply A m z x.property
  apply (contMDiffAt_subtype_iff (U := Ov(m)) (f := Germ(m) z) (x := Pr(m) z)).mp
  rw [he]
  exact facetQuotientPointedSection_contMDiff A m hP hInt z (Pr(m) z)

/-- The actual derivative of a local section of the existing projection
is a right inverse to its native tangent derivative at the actual point. -/
theorem facetActualOrbitProject_mfderiv_comp_sectionGerm (m : Mark) (z : Lv(m)) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π z.val).comp (mfderiv Iq Iz (Germ(m) z) (π z.val)) =
      ContinuousLinearMap.id ℝ (TangentSpace Iq (π z.val)) := by
  letI := ZA
  letI := QA
  have hπ := (facetActualOrbitProject_contMDiff A hP hInt z.val).mdifferentiableAt (by simp)
  have hS := (facetQuotientPointedSectionGerm_contMDiffAt A hP hInt m z).mdifferentiableAt (by simp)
  let q := π z.val
  have h₁ : mfderiv Iq Iq (π ∘ Germ(m) z) q =
      (mfderiv Iz Iq π z.val).comp (mfderiv Iq Iz (Germ(m) z) q) := by
    have hc : Germ(m) z q = z.val := facetQuotientPointedSectionGerm_center A m z
    let Dfun : Z → (facetZeroModel A →L[ℝ] (K → ℂ)) := fun p ↦ mfderiv Iz Iq π p
    have hD : Dfun (Germ(m) z q) = Dfun z.val := congrArg Dfun hc
    have hEq := congrArg (fun d : facetZeroModel A →L[ℝ] (K → ℂ) ↦
      d.comp (mfderiv Iq Iz (Germ(m) z) q)) hD
    exact (mfderiv_comp_of_eq hπ hS hc).trans hEq
  have h₂ : mfderiv Iq Iq (π ∘ Germ(m) z) q = mfderiv Iq Iq (id : Q → Q) q :=
    (facetQuotientPointedSectionGerm_project_eventually A m z).mfderiv_eq
  have h₃ : mfderiv Iq Iq (id : Q → Q) q = ContinuousLinearMap.id ℝ (TangentSpace Iq q) :=
    mfderiv_id
  exact h₁.symm.trans (h₂.trans h₃)
end Marked

section AllPoints
variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "M(" z ")" => facetQuotientActualMarkAt A hP hInt (π z)

/-- Every original point lies in a genuine original level window
for the chosen vertex atlas chart of its orbit. -/
def facetQuotientChosenLevelPoint (z : Z) : facetQuotientLevelOpens A (M(z)) :=
  ⟨z,(facetQuotientChartOpens_project_mem_iff A (M(z)) z).mp
    (facetQuotientActualMarkAt_mem_source A hP hInt (π z))⟩

local notation "Zp" => facetQuotientChosenLevelPoint A hP hInt

/-- The explicit continuous-linear splitting is the actual tangent
derivative of the chosen centered native section germ. -/
def facetActualOrbitProjectionSplitLinear (z : Z) :
    letI := ZA
    letI := QA
    TangentSpace Iq (π z) →L[ℝ] TangentSpace Iz z := by
  letI := ZA
  letI := QA
  exact mfderiv Iq Iz (facetQuotientPointedSectionGerm A (M(z)) (Zp z)) (π z)

theorem facetActualOrbitProjectionSplitLinear_comp (z : Z) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π z).comp (facetActualOrbitProjectionSplitLinear A hP hInt z) =
      ContinuousLinearMap.id ℝ (TangentSpace Iq (π z)) :=
  facetActualOrbitProject_mfderiv_comp_sectionGerm A hP hInt (M(z)) (Zp z)

theorem facetActualOrbitProject_mfderiv_surjective (z : Z) :
    letI := ZA
    letI := QA
    Surjective (mfderiv Iz Iq π z) := by
  letI := ZA
  letI := QA
  intro u
  refine ⟨facetActualOrbitProjectionSplitLinear A hP hInt z u,?_⟩
  exact DFunLike.congr_fun (facetActualOrbitProjectionSplitLinear_comp A hP hInt z) u
/-- The real rank of the actual derivative is exactly twice the size of
the original physical period index type, including the zero-rank case. -/
theorem facetActualOrbitProject_mfderiv_realRank (z : Z) :
    letI := ZA
    letI := QA
    Module.finrank ℝ (mfderiv Iz Iq π z).toLinearMap.range = 2 * Fintype.card K := by
  letI := ZA
  letI := QA
  rw [LinearMap.range_eq_top.2 (facetActualOrbitProject_mfderiv_surjective A hP hInt z),
    finrank_top]
  change Module.finrank ℝ (K → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]
end AllPoints

#print axioms facetQuotientPointedSectionGerm_apply
#print axioms facetQuotientPointedSectionGerm_center
#print axioms facetQuotientPointedSectionGerm_project_eventually
#print axioms facetQuotientPointedSectionGerm_contMDiffAt
#print axioms facetActualOrbitProject_mfderiv_comp_sectionGerm
#print axioms facetQuotientChosenLevelPoint
#print axioms facetActualOrbitProjectionSplitLinear
#print axioms facetActualOrbitProjectionSplitLinear_comp
#print axioms facetActualOrbitProject_mfderiv_surjective
#print axioms facetActualOrbitProject_mfderiv_realRank
end CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
