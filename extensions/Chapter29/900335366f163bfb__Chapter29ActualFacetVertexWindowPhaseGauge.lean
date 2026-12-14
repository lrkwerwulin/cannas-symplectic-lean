import CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
import CannasHarness.Chapter29ActualFacetCompactPhaseKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology Metric
namespace CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetCompactPhaseKernel
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice

/-- Literal unit complex phase, used only at a nonzero coordinate. -/
def facetUnitPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

theorem facetUnitPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (facetUnitPhase z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem facetUnitPhase_rotate (g : Circle) (z : ℂ) (hz : z ≠ 0) :
    facetUnitPhase ((g : ℂ) * z) (mul_ne_zero (Circle.coe_ne_zero g) hz) =
      g * facetUnitPhase z hz := by
  apply Circle.coe_injective
  simp only [facetUnitPhase_coe,Circle.coe_mul,norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

theorem facetUnitPhase_of_positive (r : ℝ) (hr : 0 < r) :
    facetUnitPhase (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne') = 1 := by
  apply Circle.coe_injective
  rw [facetUnitPhase_coe,Circle.coe_one,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact div_self (Complex.ofReal_ne_zero.mpr hr.ne')

theorem facetUnitPhase_normalize (z : ℂ) (hz : z ≠ 0) :
    (((facetUnitPhase z hz)⁻¹ : Circle) : ℂ) * z = (‖z‖ : ℂ) := by
  rw [Circle.coe_inv,facetUnitPhase_coe,inv_div,div_mul_cancel₀ _ hz]

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)
local notation "Win" => ↥(facetVertexLevelWindow A v)
local notation "G" => (↥A.indices → Circle)

/-- Actual original rotation, restricted to the already invariant
window with exactly the inherited subtype topology. -/
def facetVertexRotateWindow (g : H) (z : Win) : Win :=
  ⟨facetLevelRotation A g.val z.val,facetVertexLevelWindow_rotation A v g.val z.val z.property⟩

theorem facetVertexRotateWindow_continuous :
    Continuous (fun p : H × Win ↦ facetVertexRotateWindow A v p.1 p.2) := by
  have hx : Continuous (fun p : H × Win ↦ (p.1,p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((facetActualKernelRotation_joint_continuous A).comp hx).subtype_mk _

theorem facetVertexRotateWindow_mul (g h : H) (z : Win) :
    facetVertexRotateWindow A v g (facetVertexRotateWindow A v h z) =
      facetVertexRotateWindow A v (g*h) z := by
  letI := facetKernelAction A
  exact Subtype.ext (smul_smul g h z.val)

theorem facetVertexRotateWindow_one (z : Win) :
    facetVertexRotateWindow A v 1 z = z := by
  letI := facetKernelAction A
  exact Subtype.ext (one_smul H z.val)

/-- The actual phases on the same inactive labels are continuous on
this window, never evaluated at zero. -/
def facetVertexWindowPhases (z : Win) : T₀ :=
  fun i ↦ facetUnitPhase (z.val.val i.val) (z.property i)

theorem facetVertexWindowPhases_continuous : Continuous (facetVertexWindowPhases A v) := by
  apply continuous_pi
  intro i
  have hv : Continuous (fun z : Win ↦ z.val.val i.val) :=
    (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hN : Continuous (fun z : Win ↦ (‖z.val.val i.val‖ : ℂ)) :=
    Complex.continuous_ofReal.comp hv.norm
  exact (hv.div hN (fun z ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (z.property i)))).subtype_mk _

variable (D : FacetVertexIntegralDual A v)
local notation "Tau" => facetKernelInactiveTorusEquiv A v D

theorem facetVertexWindowPhases_rotate (g : H) (z : Win) :
    facetVertexWindowPhases A v (facetVertexRotateWindow A v g z) =
      Tau g * facetVertexWindowPhases A v z := by
  funext i
  exact facetUnitPhase_rotate (g.val i.val) (z.val.val i.val) (z.property i)

/-- Gauge parameter in the literal original monomial kernel, via
the genuine signed inverse of its original restriction homeomorphism. -/
def facetVertexWindowGauge (z : Win) : H :=
  (Tau).symm (facetVertexWindowPhases A v z)

theorem facetVertexWindowGauge_continuous : Continuous (facetVertexWindowGauge A v D) :=
  ((Tau).toHomeomorph.symm.continuous).comp (facetVertexWindowPhases_continuous A v)

theorem facetVertexWindowGauge_phase (z : Win) (i : J₀) :
    (facetVertexWindowGauge A v D z).val i.val = facetVertexWindowPhases A v z i := by
  change Tau ((Tau).symm (facetVertexWindowPhases A v z)) i = _
  rw [ContinuousMulEquiv.apply_symm_apply]

theorem facetVertexWindowGauge_rotate (g : H) (z : Win) :
    facetVertexWindowGauge A v D (facetVertexRotateWindow A v g z) =
      g * facetVertexWindowGauge A v D z := by
  unfold facetVertexWindowGauge
  rw [facetVertexWindowPhases_rotate A v D, map_mul,ContinuousMulEquiv.symm_apply_apply]

def facetVertexWindowNormalize (z : Win) : Win :=
  facetVertexRotateWindow A v (facetVertexWindowGauge A v D z)⁻¹ z

theorem facetVertexWindowNormalize_continuous :
    Continuous (facetVertexWindowNormalize A v D) :=
  (facetVertexRotateWindow_continuous A v).comp
    (((facetVertexWindowGauge_continuous A v D).inv).prodMk continuous_id)

/-- Inactive coordinates of the actual gauge-normalized point are
literally the positive real moduli of the original coordinates. -/
theorem facetVertexWindowNormalize_inactive (z : Win) (i : J₀) :
    (facetVertexWindowNormalize A v D z).val.val i.val = (‖z.val.val i.val‖ : ℂ) := by
  change ((((facetVertexWindowGauge A v D z).val i.val)⁻¹ : Circle) : ℂ) *
    z.val.val i.val = _
  rw [facetVertexWindowGauge_phase A v D z i]
  exact facetUnitPhase_normalize _ (z.property i)

theorem facetVertexWindowNormalize_rotate (g : H) (z : Win) :
    facetVertexWindowNormalize A v D (facetVertexRotateWindow A v g z) =
      facetVertexWindowNormalize A v D z := by
  unfold facetVertexWindowNormalize
  rw [facetVertexWindowGauge_rotate A v D,facetVertexRotateWindow_mul A v,mul_inv_rev,
    mul_assoc,inv_mul_cancel,mul_one]

#print axioms facetUnitPhase_rotate
#print axioms facetUnitPhase_normalize
#print axioms facetVertexRotateWindow_continuous
#print axioms facetVertexWindowPhases_continuous
#print axioms facetVertexWindowGauge_continuous
#print axioms facetVertexWindowGauge_rotate
#print axioms facetVertexWindowNormalize_inactive
#print axioms facetVertexWindowNormalize_rotate
end CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
