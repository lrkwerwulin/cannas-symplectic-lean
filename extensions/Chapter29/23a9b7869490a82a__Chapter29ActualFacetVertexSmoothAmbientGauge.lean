import CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
import CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill

local instance complexPlaneRank : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  Complex.finrank_real_complex_fact

/-- The literal phase of a smooth nowhere-zero complex-valued map is
smooth into the actual stock unit circle; this includes the native
sphere codomain chart check rather than only complex-valued smoothness. -/
theorem facetUnitPhase_contMDiff {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ E H)
    [IsManifold J ∞ M] (f : M → ℂ) (hf : ContMDiff J 𝓘(ℝ,ℂ) ∞ f) (hn : ∀ x, f x ≠ 0) :
    ContMDiff J (𝓡 1) ∞ (fun x ↦ facetUnitPhase (f x) (hn x)) := by
  have hN : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x ↦ ‖f x‖) := fun x ↦
    (contDiffAt_norm ℝ (hn x)).contMDiffAt.comp x (hf x)
  have hNinv : ContMDiff J 𝓘(ℝ,ℝ) ∞ (fun x ↦ ‖f x‖⁻¹) :=
    hN.inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hn x))
  have hZ : ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun x ↦ ((‖f x‖⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hNinv
  let g : M → ℂ := fun x ↦ f x / (‖f x‖ : ℂ)
  have hg : ContMDiff J 𝓘(ℝ,ℂ) ∞ g := by
    have hMul : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
    have h := hMul.contMDiff.comp (hf.prodMk_space hZ)
    change ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun x ↦ f x * ((‖f x‖⁻¹ : ℝ) : ℂ)) at h
    simpa only [g,Complex.ofReal_inv,div_eq_mul_inv] using h
  have hs (x : M) : g x ∈ Metric.sphere (0 : ℂ) 1 := (facetUnitPhase (f x) (hn x)).property
  exact hg.codRestrict_sphere (n := 1) hs

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (v : (K → ℝ) →L[ℝ] ℝ)
  (D : FacetVertexIntegralDual A v)

local notation "E" => (↥A.indices → ℂ)
local notation "V" => (facetPhysicalActive A v → ℂ)
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)
local notation "G" => (↥A.indices → Circle)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "I₀" => 𝓘(ℝ,CircleProductModel J₀)
local notation "IG" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "H" => (facetPhaseNormal A).ker

/-- Actual ambient domain on which all phases required by the chosen
vertex are defined. This contains the genuine lifted level window. -/
def facetVertexAmbientWindow : Opens E :=
  ⟨{z | ∀ j : J₀, z j.val ≠ 0}, by
    rw [show {z : E | ∀ j : J₀, z j.val ≠ 0} = ⋂ j : J₀, {z | z j.val ≠ 0} from by
      ext z; simp]
    exact isOpen_iInter_of_finite (fun j ↦ isOpen_ne_fun (continuous_apply j.val) continuous_const)⟩

local notation "AW" => facetVertexAmbientWindow A v

theorem facetVertexAmbientWindow_coord_contMDiff (i : ↥A.indices) :
    ContMDiff IE 𝓘(ℝ,ℂ) ∞ (fun x : AW ↦ x.val i) :=
  (contDiff_apply ℝ ℂ i).contMDiff.comp contMDiff_subtype_val

def facetVertexAmbientPhases (z : AW) : T₀ :=
  fun j ↦ facetUnitPhase (z.val j.val) (z.property j)

theorem facetVertexAmbientPhases_contMDiff :
    letI := standardCircleProductChartedSpace J₀
    ContMDiff IE I₀ ∞ (facetVertexAmbientPhases A v) := by
  letI := standardCircleProductChartedSpace J₀
  apply standardCircleProduct_contMDiff_of_coords J₀
  intro j
  exact facetUnitPhase_contMDiff IE (fun z : AW ↦ z.val j.val)
    (facetVertexAmbientWindow_coord_contMDiff A v j.val) (fun z ↦ z.property j)

def facetVertexAmbientGauge (z : AW) : H :=
  (facetKernelInactiveTorusEquiv A v D).symm (facetVertexAmbientPhases A v z)

theorem facetVertexAmbientGauge_val_contMDiff :
    letI := standardCircleProductChartedSpace ↥A.indices
    ContMDiff IE IG ∞ (fun z : AW ↦ (facetVertexAmbientGauge A v D z).val) := by
  letI := standardCircleProductChartedSpace ↥A.indices
  letI := standardCircleProductChartedSpace J₀
  exact (facetKernelSignedFill_contMDiff A v D).comp (facetVertexAmbientPhases_contMDiff A v)

/-- Ambient expression for the actual cut after the same signed gauge. -/
def facetVertexAmbientCut (z : AW) : V :=
  fun i ↦ ((((facetVertexAmbientGauge A v D z).val i.val)⁻¹ : Circle) : ℂ) * z.val i.val

theorem facetVertexAmbientCut_contMDiff :
    ContMDiff IE IV ∞ (facetVertexAmbientCut A v D) := by
  letI := standardCircleProductChartedSpace ↥A.indices
  letI := standardCircleProductLieGroup ↥A.indices
  have hC := (standardCircleProduct_complex_coe_contMDiff ↥A.indices).comp
    (facetVertexAmbientGauge_val_contMDiff A v D).inv
  apply contMDiff_pi_space.mpr
  intro i
  have hAt := (contMDiff_pi_space.mp hC) i.val
  have hMul : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
  exact hMul.contMDiff.comp (hAt.prodMk_space
    (facetVertexAmbientWindow_coord_contMDiff A v i.val))

def facetVertexWindowAmbient (z : facetVertexLevelWindow A v) : AW := ⟨z.val.val,z.property⟩

theorem facetVertexAmbientGauge_on_level (z : facetVertexLevelWindow A v) :
    facetVertexAmbientGauge A v D (facetVertexWindowAmbient A v z) = facetVertexWindowGauge A v D z := rfl

theorem facetVertexAmbientCut_on_level (hv : v ∈ P.extremePoints ℝ) (z : facetVertexLevelWindow A v) :
    facetVertexAmbientCut A v D (facetVertexWindowAmbient A v z) =
      (facetVertexWindowCut A v hv D z).val := rfl

#print axioms facetUnitPhase_contMDiff
#print axioms facetVertexAmbientWindow_coord_contMDiff
#print axioms facetVertexAmbientPhases_contMDiff
#print axioms facetVertexAmbientGauge_val_contMDiff
#print axioms facetVertexAmbientCut_contMDiff
#print axioms facetVertexAmbientGauge_on_level
#print axioms facetVertexAmbientCut_on_level
end CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge
