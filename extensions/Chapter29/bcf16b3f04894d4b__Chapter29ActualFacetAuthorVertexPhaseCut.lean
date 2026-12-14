import CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
import CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
import CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice

/-- Positive real dilation preserves the actual unit complex phase.
The normalizing division uses the literal nonzero author coordinate. -/
theorem facetAuthorUnitPhase_pos_smul (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ≠ 0)
    (h : r • z ≠ 0) : facetUnitPhase (r • z) h = facetUnitPhase z hz := by
  apply Circle.coe_injective
  simp only [facetUnitPhase_coe,Complex.real_smul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (v : (K → ℝ) →L[ℝ] ℝ)
local notation "H" => (facetPhaseNormal A).ker
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "C" => facetAuthorVertexActiveDilation A v
local notation "D" => facetAuthorDilation A
local notation "HW" => facetAuthorVertexWindowHomeomorph A v
local notation "L" => facetAuthorLevelHomeomorph A
local notation "WW" => ↥(facetAuthorVertexLevelWindow A v)
local notation "ZW" => ↥(facetVertexLevelWindow A v)

/-- The literal inactive phase readout of a point of the author's
window, not an author function defined by pulling back old phases. -/
def facetAuthorVertexWindowPhases (w : WW) : J₀ → Circle :=
  fun i ↦ facetUnitPhase (w.val.val i.val) (w.property i)

local notation "PW" => facetAuthorVertexWindowPhases A v

theorem facetAuthorVertexWindowPhases_dilation (w : WW) :
    facetVertexWindowPhases A v (HW w) = PW w := by
  funext i
  change facetUnitPhase (facetAuthorDilationScale • w.val.val i.val) _ =
    facetUnitPhase (w.val.val i.val) (w.property i)
  exact facetAuthorUnitPhase_pos_smul _ facetAuthorDilationScale_pos _ (w.property i) _

def facetAuthorVertexRotateWindow (g : H) (w : WW) : WW :=
  ⟨facetAuthorLevelRotation A g.val w.val,fun i ↦ by
    change (g.val i.val : ℂ) * w.val.val i.val ≠ 0
    exact mul_ne_zero (Circle.coe_ne_zero _) (w.property i)⟩

local notation "RW" => facetAuthorVertexRotateWindow A v

theorem facetAuthorVertexRotateWindow_dilation (g : H) (w : WW) :
    HW (RW g w) = facetVertexRotateWindow A v g (HW w) :=
  Subtype.ext (facetAuthorLevelHomeomorph_rotation A g.val w.val)

variable (Bint : FacetVertexIntegralDual A v)

/-- The same original signed kernel fill acts on the literal author
phase list. In particular no new group or identifying quotient is used. -/
def facetAuthorVertexWindowGauge (w : WW) : H :=
  (facetKernelInactiveTorusEquiv A v Bint).symm (PW w)

local notation "GW" => facetAuthorVertexWindowGauge A v Bint

theorem facetAuthorVertexWindowGauge_dilation (w : WW) :
    facetVertexWindowGauge A v Bint (HW w) = GW w := by
  simp only [facetVertexWindowGauge,facetAuthorVertexWindowGauge,facetAuthorVertexWindowPhases_dilation]

def facetAuthorVertexWindowNormalize (w : WW) : WW := RW (GW w)⁻¹ w

local notation "NW" => facetAuthorVertexWindowNormalize A v Bint

theorem facetAuthorVertexWindowNormalize_dilation (w : WW) :
    HW (NW w) = facetVertexWindowNormalize A v Bint (HW w) := by
  rw [facetAuthorVertexWindowNormalize,facetAuthorVertexRotateWindow_dilation,
    facetVertexWindowNormalize,facetAuthorVertexWindowGauge_dilation]

variable (hv : v ∈ P.extremePoints ℝ)
local notation "WB" => facetAuthorVertexRadialBase A v hv Bint
local notation "BH" => facetAuthorVertexBaseHomeomorph A v hv Bint
local notation "ZCut" => facetVertexWindowCut A v hv Bint
local notation "SW" => facetAuthorVertexPositiveSection A v hv Bint

/-- The literal active coordinates of the author's gauge-fixed point. -/
def facetAuthorVertexWindowRawCut (w : WW) : U := fun i ↦ (NW w).val.val i.val

local notation "RC" => facetAuthorVertexWindowRawCut A v Bint

theorem facetAuthorVertexWindowRawCut_dilation (w : WW) :
    C (RC w) = (ZCut (HW w)).val := by
  funext i
  calc
    _ = (HW (NW w)).val.val i.val := rfl
    _ = (facetVertexWindowNormalize A v Bint (HW w)).val.val i.val :=
      congrArg (fun z : ZW ↦ z.val.val i.val) (facetAuthorVertexWindowNormalize_dilation A v Bint w)
    _ = _ := rfl

def facetAuthorVertexWindowCut (w : WW) : ↥WB :=
  ⟨RC w,by
    rw [facetAuthorVertexRadialBase_eq_preimage,mem_preimage,facetAuthorVertexWindowRawCut_dilation]
    exact (ZCut (HW w)).property⟩

local notation "CW" => facetAuthorVertexWindowCut A v Bint hv

theorem facetAuthorVertexWindowCut_dilation (w : WW) :
    BH (CW w) = ZCut (HW w) :=
  Subtype.ext (facetAuthorVertexWindowRawCut_dilation A v Bint hv w)

theorem facetAuthorVertexWindowCut_section (u : ↥WB) : CW (SW u) = u := by
  apply (BH).injective
  rw [facetAuthorVertexWindowCut_dilation,facetAuthorVertexPositiveSection_dilation,
    facetVertexWindowCut_section]

theorem facetAuthorVertexWindowNormalize_eq_section (w : WW) :
    NW w = SW (CW w) := by
  apply (HW).injective
  rw [facetAuthorVertexWindowNormalize_dilation,facetAuthorVertexPositiveSection_dilation,
    facetAuthorVertexWindowCut_dilation,facetVertexWindowNormalize_eq_section]

theorem facetAuthorVertexWindowGauge_section (u : ↥WB) : GW (SW u) = 1 := by
  rw [← facetAuthorVertexWindowGauge_dilation,facetAuthorVertexPositiveSection_dilation,
    facetVertexWindowGauge_section]

theorem facetAuthorVertexWindowCut_eq_iff_originalOrbit (x y : WW) :
    CW x = CW y ↔ (facetAuthorOrbitRel A).r x.val y.val := by
  calc
    _ ↔ BH (CW x) = BH (CW y) :=
      ⟨congrArg BH,fun h ↦ (BH).injective h⟩
    _ ↔ (facetOrbitRel A).r (HW x).val (HW y).val := by
      rw [facetAuthorVertexWindowCut_dilation,facetAuthorVertexWindowCut_dilation]
      exact facetVertexWindowCut_eq_iff_originalOrbit A v hv Bint (HW x) (HW y)
    _ ↔ _ := (facetAuthorLevelHomeomorph_orbit_iff A x.val y.val).symm

#print axioms facetAuthorUnitPhase_pos_smul
#print axioms facetAuthorVertexWindowPhases_dilation
#print axioms facetAuthorVertexRotateWindow_dilation
#print axioms facetAuthorVertexWindowGauge_dilation
#print axioms facetAuthorVertexWindowNormalize_dilation
#print axioms facetAuthorVertexWindowRawCut_dilation
#print axioms facetAuthorVertexWindowCut_dilation
#print axioms facetAuthorVertexWindowCut_section
#print axioms facetAuthorVertexWindowNormalize_eq_section
#print axioms facetAuthorVertexWindowGauge_section
#print axioms facetAuthorVertexWindowCut_eq_iff_originalOrbit
end CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
