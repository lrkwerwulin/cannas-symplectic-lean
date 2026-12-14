import CannasHarness.Chapter29ActualFacetVertexQuotientImage
import Mathlib.Topology.OpenPartialHomeomorph.Defs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetVertexQuotientImage

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (D : FacetVertexIntegralDual A v)

local notation "Quo" => facetQuotient A
local notation "U" => (facetPhysicalActive A v → ℂ)
local notation "Win" => facetVertexLevelWindow A v
local notation "QWin" => facetVertexQuotientWindow A v
local notation "W" => facetVertexRadialBase A v hv D
local notation "Pv" => facetVertexWindowProject A v
local notation "Cut" => facetVertexWindowCut A v hv D
local notation "S" => facetVertexPositiveSection A v hv D

private theorem cut_eq_of_window_project_eq (z w : Win) (h : Pv z = Pv w) :
    Cut z = Cut w :=
  (facetVertexWindowCut_eq_iff_originalOrbit A v hv D z w).mpr
    ((facetVertexWindowProject_fiber_iff A v z w).mp h)

/-- Descent of the original window cut through the actual restricted
projection; the value is independent of the chosen lift. -/
def facetVertexQuotientCut (x : QWin) : W :=
  Cut (Classical.choose ((facetVertexWindowProject_isOpenQuotientMap A v).surjective x))

local notation "QCut" => facetVertexQuotientCut A v hv D

theorem facetVertexQuotientCut_project (z : Win) : QCut (Pv z) = Cut z :=
  cut_eq_of_window_project_eq A v hv D _ z
    (Classical.choose_spec ((facetVertexWindowProject_isOpenQuotientMap A v).surjective (Pv z)))

theorem facetVertexQuotientCut_continuous : Continuous QCut := by
  apply (facetVertexWindowProject_isOpenQuotientMap A v).isQuotientMap.continuous_iff.mpr
  have h : QCut ∘ Pv = Cut := funext (facetVertexQuotientCut_project A v hv D)
  rw [h]
  exact facetVertexWindowCut_continuous A v hv D

theorem facetVertexQuotientCut_section (u : W) : QCut (Pv (S u)) = u := by
  rw [facetVertexQuotientCut_project A v hv D,facetVertexWindowCut_section A v hv D]

theorem facetVertexQuotientSection_cut (x : QWin) : Pv (S (QCut x)) = x := by
  obtain ⟨z,rfl⟩ := (facetVertexWindowProject_isOpenQuotientMap A v).surjective x
  rw [facetVertexQuotientCut_project A v hv D]
  apply (facetVertexWindowProject_fiber_iff A v _ _).mpr
  apply (facetVertexWindowCut_eq_iff_originalOrbit A v hv D _ _).mp
  exact facetVertexWindowCut_section A v hv D (Cut z)

/-- The precise original open quotient subtype has the literal active-coordinate
homeomorphism, with the actual positive radial representative as inverse. -/
def facetVertexQuotientWindowHomeomorph : QWin ≃ₜ W where
  toFun := QCut
  invFun := Pv ∘ S
  left_inv := facetVertexQuotientSection_cut A v hv D
  right_inv := facetVertexQuotientCut_section A v hv D
  continuous_toFun := facetVertexQuotientCut_continuous A v hv D
  continuous_invFun := (facetVertexWindowProject_isOpenQuotientMap A v).continuous.comp
    (facetVertexPositiveSection_continuous A v hv D)

private def partialTo (x : Quo) : U := by
  classical
  exact if hx : x ∈ QWin then (QCut ⟨x,hx⟩).val else 0

private theorem radialBase_zero : (0 : U) ∈ W := by
  have hvP := hv.1
  have he : facetVertexAffineCovector A v hv D (0 : U) = v := by
    apply facetVertexAffineCovector_eq A v hv D 0 v
    intro i
    simpa using i.property
  intro j
  rw [he]
  have hj := (Set.ext_iff.mp A.carrier v).mp hvP
  exact lt_of_le_of_ne (hj j.val.val j.val.property) j.property

private def partialFrom (u : U) : Quo := by
  classical
  exact if hu : u ∈ W then (Pv (S ⟨u,hu⟩)).val else (Pv (S ⟨0,radialBase_zero A v hv D⟩)).val

private theorem partialTo_apply {x : Quo} (hx : x ∈ QWin) :
    partialTo A v hv D x = (QCut ⟨x,hx⟩).val := by
  classical
  simp [partialTo,hx]

private theorem partialFrom_apply {u : U} (hu : u ∈ W) :
    partialFrom A v hv D u = (Pv (S ⟨u,hu⟩)).val := by
  classical
  simp [partialFrom,hu]

/-- Explicit chart of the same quotient; only the actual projected window and
the strict-slack active-coordinate set are in its domain and image. -/
def facetVertexQuotientChart : OpenPartialHomeomorph Quo U where
  toFun := partialTo A v hv D
  invFun := partialFrom A v hv D
  source := QWin
  target := W
  map_source' := by
    intro x hx
    rw [partialTo_apply A v hv D hx]
    exact (QCut ⟨x,hx⟩).property
  map_target' := by
    intro u hu
    rw [partialFrom_apply A v hv D hu]
    exact (Pv (S ⟨u,hu⟩)).property
  left_inv' := by
    intro x hx
    rw [partialTo_apply A v hv D hx,partialFrom_apply A v hv D (QCut ⟨x,hx⟩).property]
    exact congrArg Subtype.val (facetVertexQuotientSection_cut A v hv D ⟨x,hx⟩)
  right_inv' := by
    intro u hu
    rw [partialFrom_apply A v hv D hu,partialTo_apply A v hv D (Pv (S ⟨u,hu⟩)).property]
    exact congrArg Subtype.val (facetVertexQuotientCut_section A v hv D ⟨u,hu⟩)
  open_source := facetVertexQuotientWindow_isOpen A v
  open_target := facetVertexRadialBase_isOpen A v hv D
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    have he : (QWin).restrict (partialTo A v hv D) = fun x : QWin ↦ (QCut x).val :=
      funext fun x ↦ partialTo_apply A v hv D x.property
    rw [he]
    exact continuous_subtype_val.comp (facetVertexQuotientCut_continuous A v hv D)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have he : (W).restrict (partialFrom A v hv D) = fun u : W ↦ (Pv (S u)).val :=
      funext fun u ↦ partialFrom_apply A v hv D u.property
    rw [he]
    exact continuous_subtype_val.comp (facetVertexQuotientWindowHomeomorph A v hv D).symm.continuous

local notation "Ch" => facetVertexQuotientChart A v hv D

theorem facetVertexQuotientChart_source : (Ch).source = QWin := rfl
theorem facetVertexQuotientChart_target : (Ch).target = W := rfl

theorem facetVertexQuotientChart_apply {x : Quo} (hx : x ∈ QWin) :
    Ch x = (QCut ⟨x,hx⟩).val :=
  partialTo_apply A v hv D hx

theorem facetVertexQuotientChart_on_projection (z : Win) :
    Ch (facetActualOrbitProject A z.val) = (Cut z).val := by
  change Ch (Pv z).val = (Cut z).val
  rw [facetVertexQuotientChart_apply A v hv D (Pv z).property,
    facetVertexQuotientCut_project A v hv D]

theorem facetVertexQuotientChart_symm_apply {u : U} (hu : u ∈ W) :
    (Ch).symm u = facetActualOrbitProject A (S ⟨u,hu⟩).val :=
  partialFrom_apply A v hv D hu

#print axioms facetVertexQuotientCut_project
#print axioms facetVertexQuotientCut_continuous
#print axioms facetVertexQuotientCut_section
#print axioms facetVertexQuotientSection_cut
#print axioms facetVertexQuotientWindowHomeomorph
#print axioms facetVertexQuotientChart
#print axioms facetVertexQuotientChart_source
#print axioms facetVertexQuotientChart_target
#print axioms facetVertexQuotientChart_apply
#print axioms facetVertexQuotientChart_on_projection
#print axioms facetVertexQuotientChart_symm_apply
end CannasHarness.Chapter29ActualFacetVertexQuotientChart
