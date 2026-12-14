import CannasHarness.Chapter29ActualFacetVertexNativeGaugeAndCut
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetLiveKernelJointAction
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetVertexNativeGaugeAndCut

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Ih" => 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A m.vertex))
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)
local notation "Ip" => (Ih).prod Ir
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Gauge" => facetVertexWindowGauge A m.vertex m.dual
local notation "Cut" => facetVertexWindowCut A m.vertex m.isVertex m.dual
local notation "Rot" => facetVertexRotateWindow A m.vertex
local notation "S" => facetVertexPositiveSection A m.vertex m.isVertex m.dual
local notation "Old" => facetVertexWindowOrbitHomeomorph A m.vertex m.isVertex m.dual
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual

def facetVertexNativeOrbitProductForward (z : Lv) : H × Rv :=
  (facetVertexNativeWindowGauge A m z,facetVertexNativeWindowCut A m z)

def facetVertexNativeOrbitProductInverse (p : H × Rv) : Lv := Rot p.1 (S p.2)

def facetVertexNativeOrbitMap (z : Lv) (g : H) : Lv := Rot g z

theorem facetVertexWindowOrbitProduct_forward_contMDiff :
    letI := ZA
    letI := HA
    ContMDiff Iz Ip ∞ (facetVertexNativeOrbitProductForward A m) := by
  letI := ZA
  letI := HA
  exact (facetVertexWindowGauge_native_contMDiff A m hP hInt).prodMk
    (facetVertexWindowCut_native_contMDiff A m hP hInt)

theorem facetVertexWindowOrbitProduct_inverse_contMDiff :
    letI := ZA
    letI := HA
    ContMDiff Ip Iz ∞ (facetVertexNativeOrbitProductInverse A m) := by
  letI := ZA
  letI := HA
  apply (ContMDiff.subtypeVal_comp_iff Lv (facetVertexNativeOrbitProductInverse A m)).mp
  have hs := facetVertexPositiveSection_contMDiff_level A m.vertex m.isVertex m.dual hP hV
  have h1 : ContMDiff Ip Ih ∞ (Prod.fst : H × Rv → H) := contMDiff_fst
  have h2 : ContMDiff Ip Ir ∞ (Prod.snd : H × Rv → Rv) := contMDiff_snd
  have hk : ContMDiff Ip ((Ih).prod Iz) ∞ (fun p : H × Rv ↦ (p.1,(S p.2).val)) :=
    h1.prodMk (hs.comp h2)
  exact (facetKernelActualJointRotation_contMDiff A hP hV m.vertex m.dual).comp hk

/-- The precise previous topological product, now upgraded to a native
smooth diffeomorphism with the same zero level, original kernel and
positive base. The two smooth structures are the previously fixed ones. -/
def facetVertexWindowOrbitDiffeomorph :
    letI := ZA
    letI := HA
    Diffeomorph Iz Ip Lv (H × Rv) ∞ := by
  letI := ZA
  letI := HA
  exact {
    toEquiv := {
      toFun := facetVertexNativeOrbitProductForward A m
      invFun := facetVertexNativeOrbitProductInverse A m
      left_inv := (Old).left_inv
      right_inv := (Old).right_inv }
    contMDiff_toFun := facetVertexWindowOrbitProduct_forward_contMDiff A m hP hInt
    contMDiff_invFun := facetVertexWindowOrbitProduct_inverse_contMDiff A m hP hInt }

local notation "Φ" => facetVertexWindowOrbitDiffeomorph A m hP hInt

theorem facetVertexWindowOrbitDiffeomorph_apply (z : Lv) :
    letI := ZA
    letI := HA
    Φ z = (Gauge z,(Cut z : Rv)) := rfl

theorem facetVertexWindowOrbitDiffeomorph_symm_apply (p : H × Rv) :
    letI := ZA
    letI := HA
    (Φ).symm p = Rot p.1 (S p.2) := rfl

theorem facetVertexWindowOrbitDiffeomorph_equivariant (g : H) (z : Lv) :
    letI := ZA
    letI := HA
    Φ (Rot g z) = (g * (Φ z).1,(Φ z).2) := by
  letI := ZA
  letI := HA
  exact Prod.ext (facetVertexWindowGauge_rotate A m.vertex m.dual g z)
    (facetVertexWindowCut_rotate A m.vertex m.isVertex m.dual g z)

/-- The orbit map on precisely the lifted original window, for the same
original kernel atlas and the actual action. -/
theorem facetVertexWindowOrbitMap_contMDiff (z : Lv) :
    letI := ZA
    letI := HA
    ContMDiff Ih Iz ∞ (facetVertexNativeOrbitMap A m z) := by
  letI := ZA
  letI := HA
  let u : Rv := Cut z
  let q : H := Gauge z
  have h : ContMDiff Ih Ip ∞ (fun g : H ↦ (g*q,u)) := by
    letI := facetKernelNative_lieGroup A m.vertex m.dual
    exact (contMDiff_id.mul contMDiff_const).prodMk contMDiff_const
  have he (g : H) : (Φ).symm (g*q,u) = Rot g z := by
    rw [facetVertexWindowOrbitDiffeomorph_symm_apply,← facetVertexRotateWindow_mul]
    exact congrArg (Rot g) (facetVertexWindow_reconstruct A m.vertex m.isVertex m.dual z)
  rw [show (facetVertexNativeOrbitMap A m z) = (Φ).symm ∘ (fun g ↦ (g*q,u)) from funext fun g ↦ (he g).symm]
  exact (Φ).symm.contMDiff.comp h

#print axioms facetVertexWindowOrbitProduct_forward_contMDiff
#print axioms facetVertexWindowOrbitProduct_inverse_contMDiff
#print axioms facetVertexWindowOrbitDiffeomorph
#print axioms facetVertexWindowOrbitDiffeomorph_apply
#print axioms facetVertexWindowOrbitDiffeomorph_symm_apply
#print axioms facetVertexWindowOrbitDiffeomorph_equivariant
#print axioms facetVertexWindowOrbitMap_contMDiff
end CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
