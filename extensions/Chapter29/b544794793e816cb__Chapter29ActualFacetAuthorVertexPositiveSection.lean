import CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
import CannasHarness.Chapter29ActualFacetAuthorLevelDilation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "D" => facetAuthorDilation A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A

theorem facetAuthorDilation_coordinate_ne_zero (w : EA) (i : ↥A.indices) :
    D w i ≠ 0 ↔ w i ≠ 0 := by
  rw [facetAuthorDilation_apply,Complex.real_smul,mul_ne_zero_iff]
  exact and_iff_right (Complex.ofReal_ne_zero.mpr facetAuthorDilationScale_pos.ne')

variable (v : (K → ℝ) →L[ℝ] ℝ)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "C" => facetAuthorVertexActiveDilation A v
local notation "ZW" => facetVertexLevelWindow A v

/-- Actual author's window in its literal zero carrier: no inactive
original complex coordinate is zero. -/
def facetAuthorVertexLevelWindow : Set W := {w | ∀ i : J₀, w.val i.val ≠ 0}

local notation "WW" => facetAuthorVertexLevelWindow A v

theorem facetAuthorVertexLevelWindow_mem_iff (w : W) : w ∈ WW ↔ L w ∈ ZW := by
  simp only [facetAuthorVertexLevelWindow,facetVertexLevelWindow,mem_setOf_eq,
    facetAuthorLevelHomeomorph_val,facetAuthorDilation_coordinate_ne_zero]

theorem facetAuthorVertexLevelWindow_isOpen : IsOpen WW := by
  have h : WW = L ⁻¹' ZW := Set.ext (facetAuthorVertexLevelWindow_mem_iff A v)
  rw [h]
  exact (facetVertexLevelWindow_isOpen A v).preimage (L).continuous

def facetAuthorVertexWindowHomeomorph : ↥WW ≃ₜ ↥ZW where
  toFun w := ⟨L w.val,(facetAuthorVertexLevelWindow_mem_iff A v w.val).mp w.property⟩
  invFun z := ⟨(L).symm z.val,(facetAuthorVertexLevelWindow_mem_iff A v _).mpr (by
    rw [(L).apply_symm_apply]
    exact z.property)⟩
  left_inv w := Subtype.ext ((L).symm_apply_apply w.val)
  right_inv z := Subtype.ext ((L).apply_symm_apply z.val)
  continuous_toFun := ((L).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((L).symm.continuous.comp continuous_subtype_val).subtype_mk _

local notation "HW" => facetAuthorVertexWindowHomeomorph A v

theorem facetAuthorVertexWindowHomeomorph_val (w : ↥WW) : (HW w).val = L w.val := rfl

variable (hv : v ∈ P.extremePoints ℝ) (Bint : FacetVertexIntegralDual A v)
local notation "B" => facetAuthorVertexRadialBase A v hv Bint
local notation "BH" => facetAuthorVertexBaseHomeomorph A v hv Bint
local notation "QW" => facetAuthorVertexAffineCovector A v hv Bint
local notation "R" => facetAuthorVertexInactiveRadius A v hv Bint
local notation "SZ" => facetVertexPositiveSection A v hv Bint

/-- The literal author representative: original active coordinates u
and the prescribed positive real w radii in the inactive coordinates. -/
def facetAuthorVertexRadialTuple (u : U) : EA := by
  classical
  exact fun i ↦ if hi : v (realRow (A.rows i.val)) = A.bounds i.val then u ⟨i,hi⟩
    else (R u ⟨i,hi⟩ : ℂ)

local notation "TW" => facetAuthorVertexRadialTuple A v hv Bint

theorem facetAuthorVertexRadialTuple_active (u : U) (i : J) : TW u i.val = u i := by
  simp [facetAuthorVertexRadialTuple,i.property]

theorem facetAuthorVertexRadialTuple_inactive (u : U) (i : J₀) :
    TW u i.val = (R u i : ℂ) := by
  simp [facetAuthorVertexRadialTuple,i.property]

theorem facetAuthorVertexRadialTuple_dilation (u : U) :
    D (TW u) = facetVertexRadialTuple A v hv Bint (C u) := by
  funext i
  by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
  · let j : J := ⟨i,hi⟩
    change D (TW u) j.val = facetVertexRadialTuple A v hv Bint (C u) j.val
    rw [facetAuthorDilation_apply,facetAuthorVertexRadialTuple_active,facetVertexRadialTuple_active,
      facetAuthorVertexActiveDilation_apply]
  · let j : J₀ := ⟨i,hi⟩
    change D (TW u) j.val = facetVertexRadialTuple A v hv Bint (C u) j.val
    rw [facetAuthorDilation_apply,facetAuthorVertexRadialTuple_inactive,facetVertexRadialTuple_inactive,
      facetAuthorVertexInactiveRadius_dilation]
    simp only [Complex.real_smul,Complex.ofReal_mul]

theorem facetAuthorVertexRadialTuple_physicalGraph (u : ↥B) :
    facetAuthorFeasibleCovectorGraph A (TW u.val) (QW u.val) := by
  apply (facetAuthorFeasibleCovectorGraph_iff_normalized A _ _).mpr
  rw [facetAuthorVertexRadialTuple_dilation,facetAuthorVertexAffineCovector_eq_normalized]
  exact facetVertexRadialTuple_physicalGraph A v hv Bint (BH u)

/-- Construct the literal author positive section in the actual window,
using the independently written tuple and the genuine old normal kernel. -/
def facetAuthorVertexPositiveSection (u : ↥B) : ↥WW :=
  ⟨⟨TW u.val,(facetAuthorAffineKernelLevel_iff_normalized A _).mpr (by
      rw [facetAuthorVertexRadialTuple_dilation]
      exact (SZ (BH u)).val.property)⟩,fun i ↦ by
    change TW u.val i.val ≠ 0
    rw [facetAuthorVertexRadialTuple_inactive]
    exact Complex.ofReal_ne_zero.mpr (facetAuthorVertexInactiveRadius_pos A v hv Bint u i).ne'⟩

local notation "SW" => facetAuthorVertexPositiveSection A v hv Bint

theorem facetAuthorVertexPositiveSection_active (u : ↥B) (i : J) :
    (SW u).val.val i.val = u.val i :=
  facetAuthorVertexRadialTuple_active A v hv Bint u.val i

theorem facetAuthorVertexPositiveSection_inactive (u : ↥B) (i : J₀) :
    (SW u).val.val i.val = (R u.val i : ℂ) :=
  facetAuthorVertexRadialTuple_inactive A v hv Bint u.val i

theorem facetAuthorVertexPositiveSection_dilation (u : ↥B) :
    HW (SW u) = SZ (BH u) :=
  Subtype.ext (Subtype.ext (facetAuthorVertexRadialTuple_dilation A v hv Bint u.val))

theorem facetAuthorVertexPositiveSection_continuous : Continuous SW := by
  have h : SW = (HW).symm ∘ SZ ∘ BH := by
    funext u
    apply (HW).injective
    change HW (SW u) = HW ((HW).symm (SZ (BH u)))
    rw [(HW).apply_symm_apply,facetAuthorVertexPositiveSection_dilation]
  rw [h]
  exact (HW).symm.continuous.comp
    ((facetVertexPositiveSection_continuous A v hv Bint).comp (BH).continuous)

#print axioms facetAuthorDilation_coordinate_ne_zero
#print axioms facetAuthorVertexLevelWindow_mem_iff
#print axioms facetAuthorVertexLevelWindow_isOpen
#print axioms facetAuthorVertexWindowHomeomorph
#print axioms facetAuthorVertexWindowHomeomorph_val
#print axioms facetAuthorVertexRadialTuple_active
#print axioms facetAuthorVertexRadialTuple_inactive
#print axioms facetAuthorVertexRadialTuple_dilation
#print axioms facetAuthorVertexRadialTuple_physicalGraph
#print axioms facetAuthorVertexPositiveSection_active
#print axioms facetAuthorVertexPositiveSection_inactive
#print axioms facetAuthorVertexPositiveSection_dilation
#print axioms facetAuthorVertexPositiveSection_continuous
end CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
