import CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (D : FacetVertexIntegralDual A v)
local notation "H" => (facetPhaseNormal A).ker
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)
local notation "W" => ↥(facetVertexRadialBase A v hv D)
local notation "Win" => ↥(facetVertexLevelWindow A v)
local notation "S" => facetVertexPositiveSection A v hv D
local notation "Q" => facetVertexAffineCovector A v hv D
local notation "Gg" => facetVertexWindowGauge A v D
local notation "Rot" => facetVertexRotateWindow A v
local notation "Norm" => facetVertexWindowNormalize A v D
local notation "Ph" => facetVertexWindowPhases A v

/-- Original local quotient readout: take the literal active complex
coordinates after the actual inactive phases have been normalized. -/
def facetVertexWindowCut (z : Win) : W :=
  ⟨fun i : J ↦ (Norm z).val.val i.val,
    facetVertexWindow_active_mem_base A v hv D (Norm z)⟩

local notation "Cut" => facetVertexWindowCut A v hv D

theorem facetVertexWindowCut_continuous : Continuous Cut := by
  have h : Continuous (fun z : Win ↦ fun i : J ↦ (Norm z).val.val i.val) := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.val).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp (facetVertexWindowNormalize_continuous A v D)))
  exact h.subtype_mk _

theorem facetVertexWindowCut_rotate (g : H) (z : Win) :
    Cut (Rot g z) = Cut z := by
  apply Subtype.ext
  funext i
  change (Norm (Rot g z)).val.val i.val = (Norm z).val.val i.val
  rw [facetVertexWindowNormalize_rotate A v D]

theorem facetVertexWindowPhases_section (u : W) : Ph (S u) = 1 := by
  funext i
  have h : (S u).val.val i.val = (facetVertexInactiveRadius A v hv D u.val i : ℂ) :=
    facetVertexRadialTuple_inactive A v hv D u.val i
  have hp := facetVertexInactiveRadius_pos A v hv D u i
  apply Circle.coe_injective
  change (facetUnitPhase ((S u).val.val i.val) ((S u).property i) : ℂ) = 1
  rw [facetUnitPhase_coe,h]
  exact congrArg (fun x : Circle ↦ (x : ℂ))
    (facetUnitPhase_of_positive (facetVertexInactiveRadius A v hv D u.val i) hp)

theorem facetVertexWindowGauge_section (u : W) : Gg (S u) = 1 := by
  unfold facetVertexWindowGauge
  rw [facetVertexWindowPhases_section A v hv D,map_one]

theorem facetVertexWindowNormalize_section (u : W) : Norm (S u) = S u := by
  unfold facetVertexWindowNormalize
  rw [facetVertexWindowGauge_section A v hv D,inv_one,facetVertexRotateWindow_one A v]

theorem facetVertexWindowCut_section (u : W) : Cut (S u) = u := by
  apply Subtype.ext
  funext i
  change (Norm (S u)).val.val i.val = u.val i
  rw [facetVertexWindowNormalize_section A v hv D]
  exact facetVertexRadialTuple_active A v hv D u.val i

/-- Complete genuine recovery of the normalized original tuple from
its active coordinates. The inactive moduli follow from the same
physical affine covector, not from a new radius witness. -/
theorem facetVertexWindowNormalize_eq_section (z : Win) : Norm z = S (Cut z) := by
  let n := Norm z
  let u := Cut z
  have hq : Q u.val = facetPhysicalMomentAtZero A n.val :=
    facetVertexAffineCovector_at_level A v hv D n.val
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change n.val.val i = facetVertexRadialTuple A v hv D u.val i
  by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
  · exact (facetVertexRadialTuple_active A v hv D u.val ⟨i,hi⟩).symm
  · let j : J₀ := ⟨i,hi⟩
    have hN : n.val.val i = (‖z.val.val i‖ : ℂ) :=
      facetVertexWindowNormalize_inactive A v D z j
    have hR := (facetPhysicalMomentAtZero_graph A n.val).2 i
    rw [hN,Complex.normSq_ofReal] at hR
    rw [hN,facetVertexRadialTuple_inactive A v hv D u.val j]
    apply congrArg (fun r : ℝ ↦ (r : ℂ))
    change ‖z.val.val i‖ = Real.sqrt (2 * (A.bounds i.val - Q u.val (realRow (A.rows i.val))))
    rw [hq,← hR,Real.sqrt_mul_self (norm_nonneg (z.val.val i))]

theorem facetVertexWindow_reconstruct (z : Win) : Rot (Gg z) (S (Cut z)) = z := by
  rw [← facetVertexWindowNormalize_eq_section A v hv D z,facetVertexWindowNormalize,
    facetVertexRotateWindow_mul A v,mul_inv_cancel,facetVertexRotateWindow_one A v]

/-- The actual original open window is continuously the genuine old
kernel times the actual open base of active coordinates. The inverse
uses the literal positive section and the same original action. -/
def facetVertexWindowOrbitHomeomorph : Win ≃ₜ H × W where
  toFun z := (Gg z,Cut z)
  invFun p := Rot p.1 (S p.2)
  left_inv := facetVertexWindow_reconstruct A v hv D
  right_inv p := by
    change (Gg (Rot p.1 (S p.2)),Cut (Rot p.1 (S p.2))) = p
    apply Prod.ext
    · rw [facetVertexWindowGauge_rotate A v D,facetVertexWindowGauge_section A v hv D,mul_one]
    · rw [facetVertexWindowCut_rotate A v hv D,facetVertexWindowCut_section A v hv D]
  continuous_toFun := (facetVertexWindowGauge_continuous A v D).prodMk
    (facetVertexWindowCut_continuous A v hv D)
  continuous_invFun := (facetVertexRotateWindow_continuous A v).comp
    (continuous_fst.prodMk ((facetVertexPositiveSection_continuous A v hv D).comp continuous_snd))

/-- Equality of the local readouts exactly detects original kernel
orbits in the unchanged original level, in both directions. -/
theorem facetVertexWindowCut_eq_iff_originalOrbit (x y : Win) :
    Cut x = Cut y ↔ (facetOrbitRel A).r x.val y.val := by
  rw [facetOrbitRel_iff A]
  constructor
  · intro h
    let g : H := Gg x * (Gg y)⁻¹
    have hrot : Rot g y = x := by
      calc
        Rot g y = Rot g (Rot (Gg y) (S (Cut y))) := congrArg (Rot g)
          (facetVertexWindow_reconstruct A v hv D y).symm
        _ = Rot (Gg x) (S (Cut x)) := by
          rw [facetVertexRotateWindow_mul A v,← h]
          change Rot (Gg x * (Gg y)⁻¹ * Gg y) (S (Cut x)) = _
          rw [inv_mul_cancel_right]
        _ = x := facetVertexWindow_reconstruct A v hv D x
    exact ⟨g.val,g.property,congrArg Subtype.val hrot⟩
  · rintro ⟨g,hg,he⟩
    let n : H := ⟨g,hg⟩
    have hh : Rot n y = x := Subtype.ext he
    rw [← hh,facetVertexWindowCut_rotate A v hv D]

theorem facetVertexWindowCut_isOpenMap : IsOpenMap Cut :=
  isOpenMap_snd.comp (facetVertexWindowOrbitHomeomorph A v hv D).isOpenMap

theorem facetVertexWindowCut_surj : Surjective Cut :=
  fun u ↦ ⟨S u,facetVertexWindowCut_section A v hv D u⟩

#print axioms facetVertexWindowCut_continuous
#print axioms facetVertexWindowCut_rotate
#print axioms facetVertexWindowPhases_section
#print axioms facetVertexWindowCut_section
#print axioms facetVertexWindowNormalize_eq_section
#print axioms facetVertexWindowOrbitHomeomorph
#print axioms facetVertexWindowCut_eq_iff_originalOrbit
#print axioms facetVertexWindowCut_isOpenMap
#print axioms facetVertexWindowCut_surj
end CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
