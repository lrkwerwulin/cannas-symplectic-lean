import CannasHarness.Chapter29ActualFacetAuthorLinearDilation
import CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (v : (K → ℝ) →L[ℝ] ℝ)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "c" => facetAuthorDilationScale

/-- Restrict the positive w→z scalar to the same literal active slots. -/
def facetAuthorVertexActiveDilation : U ≃L[ℝ] U :=
  (Units.mk0 c (ne_of_gt facetAuthorDilationScale_pos)) • ContinuousLinearEquiv.refl ℝ U

local notation "C" => facetAuthorVertexActiveDilation A v

theorem facetAuthorVertexActiveDilation_apply (u : U) (i : J) : C u i = c • u i := rfl

theorem facetAuthorVertexActiveDilation_normSq (u : U) (i : J) :
    Complex.normSq (C u i) = (2 * Real.pi) * Complex.normSq (u i) := by
  rw [facetAuthorVertexActiveDilation_apply,Complex.real_smul,Complex.normSq_mul,
    Complex.normSq_ofReal,← pow_two,facetAuthorDilationScale_sq]

variable (hv : v ∈ P.extremePoints ℝ) (Bint : FacetVertexIntegralDual A v)
local notation "ZQ" => facetVertexAffineCovector A v hv Bint
local notation "ZW" => facetVertexRadialBase A v hv Bint

/-- Solve the physical actual covector directly in the original active
basis using the author's literal λᵢ−π|uᵢ|², without changing P. -/
def facetAuthorVertexAffineCovector (u : U) : V :=
  ∑ i : J, (A.bounds i.val.val - Real.pi * Complex.normSq (u i)) •
    ((facetVertexOriginalRealBasis A v hv Bint).coord i).toContinuousLinearMap

local notation "WQ" => facetAuthorVertexAffineCovector A v hv Bint

theorem facetAuthorVertexAffineCovector_active (u : U) (i : J) :
    WQ u (realRow (A.rows i.val.val)) = A.bounds i.val.val - Real.pi * Complex.normSq (u i) := by
  classical
  rw [← facetVertexOriginalRealBasis_col A v hv Bint i]
  simp [facetAuthorVertexAffineCovector,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,mul_ite]

theorem facetAuthorVertexAffineCovector_eq_normalized (u : U) :
    WQ u = ZQ (C u) := by
  symm
  apply facetVertexAffineCovector_eq
  intro i
  rw [facetAuthorVertexAffineCovector_active,facetAuthorVertexActiveDilation_normSq]
  ring

/-- The literal open author active radius base: strict slack only for
inactive facets, on the same actual q_w and original facet bounds. -/
def facetAuthorVertexRadialBase : Set U :=
  {u | ∀ i : J₀, WQ u (realRow (A.rows i.val.val)) < A.bounds i.val.val}

local notation "WW" => facetAuthorVertexRadialBase A v hv Bint

theorem facetAuthorVertexRadialBase_eq_preimage : WW = C ⁻¹' ZW := by
  ext u
  simp only [facetAuthorVertexRadialBase,facetVertexRadialBase,mem_setOf_eq,mem_preimage,
    facetAuthorVertexAffineCovector_eq_normalized]

theorem facetAuthorVertexRadialBase_isOpen : IsOpen WW := by
  rw [facetAuthorVertexRadialBase_eq_preimage]
  exact (facetVertexRadialBase_isOpen A v hv Bint).preimage (C).continuous

/-- Positive scalar transport between the two literal parameter domains. -/
def facetAuthorVertexBaseHomeomorph : ↥WW ≃ₜ ↥ZW where
  toFun u := ⟨C u.val,
    (Set.ext_iff.mp (facetAuthorVertexRadialBase_eq_preimage A v hv Bint) u.val).mp u.property⟩
  invFun z := ⟨(C).symm z.val,
    (Set.ext_iff.mp (facetAuthorVertexRadialBase_eq_preimage A v hv Bint) ((C).symm z.val)).mpr (by
      change C ((C).symm z.val) ∈ ZW
      rw [(C).apply_symm_apply]
      exact z.property)⟩
  left_inv u := Subtype.ext ((C).symm_apply_apply u.val)
  right_inv z := Subtype.ext ((C).apply_symm_apply z.val)
  continuous_toFun := ((C).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((C).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The author's positive real inactive coordinate, defined literally
as √((λ_i − q_w(β_i))/π). -/
def facetAuthorVertexInactiveRadius (u : U) (i : J₀) : ℝ :=
  Real.sqrt ((A.bounds i.val.val - WQ u (realRow (A.rows i.val.val))) / Real.pi)

theorem facetAuthorVertexInactiveRadius_pos (u : ↥WW) (i : J₀) :
    0 < facetAuthorVertexInactiveRadius A v hv Bint u.val i := by
  exact Real.sqrt_pos.2 (div_pos (sub_pos.mpr (u.property i)) Real.pi_pos)

theorem facetAuthorVertexInactiveRadius_dilation (u : U) (i : J₀) :
    facetVertexInactiveRadius A v hv Bint (C u) i =
      c * facetAuthorVertexInactiveRadius A v hv Bint u i := by
  rw [facetVertexInactiveRadius,facetAuthorVertexInactiveRadius,← facetAuthorVertexAffineCovector_eq_normalized]
  let r := A.bounds i.val.val - WQ u (realRow (A.rows i.val.val))
  change Real.sqrt (2 * r) = c * Real.sqrt (r / Real.pi)
  have h : 2 * r = (2 * Real.pi) * (r / Real.pi) := by
    field_simp [Real.pi_ne_zero]
  rw [h]
  exact Real.sqrt_mul (by positivity) _

#print axioms facetAuthorVertexActiveDilation_apply
#print axioms facetAuthorVertexActiveDilation_normSq
#print axioms facetAuthorVertexAffineCovector_active
#print axioms facetAuthorVertexAffineCovector_eq_normalized
#print axioms facetAuthorVertexRadialBase_eq_preimage
#print axioms facetAuthorVertexRadialBase_isOpen
#print axioms facetAuthorVertexBaseHomeomorph
#print axioms facetAuthorVertexInactiveRadius_pos
#print axioms facetAuthorVertexInactiveRadius_dilation
end CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
