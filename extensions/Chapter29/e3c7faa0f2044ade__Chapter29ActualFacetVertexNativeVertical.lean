import CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
import CannasHarness.Chapter29NativeProductVerticalLemma
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexNativeVertical
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
open CannasHarness.Chapter29NativeProductVerticalLemma

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)

local notation "H" => (facetPhaseNormal A).ker
local notation "Ez" => facetZeroModel A
local notation "Eh" => CircleProductModel (facetPhysicalInactive A m.vertex)
local notation "Er" => (facetPhysicalActive A m.vertex → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ih" => 𝓘(ℝ,Eh)
local notation "Ir" => 𝓘(ℝ,Er)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Ip" => (Ih).prod Ir
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Ov" => facetQuotientChartOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Pr" => facetQuotientProjectedLevelWindowPoint A m
local notation "Orbit" => facetVertexNativeOrbitMap A m
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual

/-- Literal right multiplication on the same original kernel, equipped
with its verified genuine native Lie atlas. -/
def facetNativeKernelRightTranslate (g : H) :
    letI := HA
    Diffeomorph Ih Ih H H ∞ := by
  letI := HA
  letI := facetKernelNative_lieGroup A m.vertex m.dual
  exact {
    toEquiv := Equiv.mulRight g
    contMDiff_toFun := contMDiff_id.mul contMDiff_const
    contMDiff_invFun := contMDiff_id.mul contMDiff_const }

local notation "R" => facetNativeKernelRightTranslate A m

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Φ" => facetVertexWindowOrbitDiffeomorph A m hP hInt
local notation "Ψ" => facetVertexQuotientWindowDiffeomorph A m hP hInt

/-- The differential of the actual native quotient-window projection
reads exactly the second product tangent component. -/
theorem facetVertexNativeProjection_derivative_snd (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    ∀ u : TangentSpace Iz z,
      (mfderiv Iq Ir (Ψ : Ov → Rv) (Pr z)) ((mfderiv Iz Iq (Pr : Lv → Ov) z) u) =
        ((mfderiv Iz Ip (Φ : Lv → H × Rv) z) u).2 := by
  letI := ZA
  letI := QA
  letI := HA
  have he : (Ψ : Ov → Rv) ∘ (Pr : Lv → Ov) = (Prod.snd : H × Rv → Rv) ∘ (Φ : Lv → H × Rv) :=
    funext (facetVertexNativeProduct_over_projection A m hP hInt)
  intro u
  exact nativeProductProjection_jet (Φ) (Ψ) (Pr : Lv → Ov)
    (facetVertexProjectedLevelWindowPoint_contMDiff A m hP hInt) he z u

/-- The differential of the actual kernel orbit map in this product is
right translation in the original phase factor and zero in the base. -/
theorem facetVertexNativeOrbitMap_derivative_in_product (z : Lv) :
    letI := ZA
    letI := HA
    ∀ a : TangentSpace Ih (1 : H),
      (mfderiv Iz Ip (Φ : Lv → H × Rv) z) ((mfderiv Ih Iz (Orbit z) (1 : H)) a) =
        ((mfderiv Ih Ih (R (Φ z).1 : H → H) (1 : H)) a,0) := by
  letI := ZA
  letI := HA
  have hp : (Orbit z) (1 : H) = z := facetVertexRotateWindow_one A m.vertex z
  have he : (Φ : Lv → H × Rv) ∘ (Orbit z) = fun g : H ↦ ((R (Φ z).1) g,(Φ z).2) :=
    funext fun g ↦ facetVertexWindowOrbitDiffeomorph_equivariant A m hP hInt g z
  intro a
  exact nativeProductFirstFactor_jet (Φ) (R (Φ z).1) (Orbit z)
    (facetVertexWindowOrbitMap_contMDiff A m hP hInt z) z (1 : H) hp (Φ z).2 he a

/-- On the actual source window, precisely the tangent directions of this
original kernel orbit are killed by the actual projected-window differential. -/
theorem facetVertexNativeProjection_ker_eq_localOrbitTangent (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    (mfderiv Iz Iq (Pr : Lv → Ov) z).ker =
      (mfderiv Ih Iz (Orbit z) (1 : H)).range := by
  letI := ZA
  letI := QA
  letI := HA
  let d := mfderiv Iz Ip (Φ : Lv → H × Rv) z
  let q := mfderiv Iq Ir (Ψ : Ov → Rv) (Pr z)
  let dp := mfderiv Iz Iq (Pr : Lv → Ov) z
  let dO := mfderiv Ih Iz (Orbit z) (1 : H)
  let dr := mfderiv Ih Ih (R (Φ z).1 : H → H) (1 : H)
  have hinj : Injective d := ((Φ).mfderivToContinuousLinearEquiv (by simp) z).injective
  have hq : Injective q := ((Ψ).mfderivToContinuousLinearEquiv (by simp) (Pr z)).injective
  have hr : Surjective dr := ((R (Φ z).1).mfderivToContinuousLinearEquiv (by simp) (1 : H)).surjective
  have hd (u : Ez) : q (dp u) = (d u).2 :=
    facetVertexNativeProjection_derivative_snd A m hP hInt z u
  have ha (a : Eh) : d (dO a) = (dr a,0) :=
    facetVertexNativeOrbitMap_derivative_in_product A m hP hInt z a
  ext u
  constructor
  · intro hu
    have hu' : dp u = 0 := hu
    have hzero : (d u).2 = 0 := (hd u).symm.trans ((congrArg q hu').trans (map_zero q))
    obtain ⟨a,ha'⟩ := hr (d u).1
    exact ⟨a,hinj ((ha a).trans (Prod.ext ha' hzero.symm))⟩
  · rintro ⟨a,rfl⟩
    apply hq
    exact (hd (dO a)).trans ((congrArg Prod.snd (ha a)).trans (map_zero q).symm)

#print axioms facetNativeKernelRightTranslate
#print axioms facetVertexNativeProjection_derivative_snd
#print axioms facetVertexNativeOrbitMap_derivative_in_product
#print axioms facetVertexNativeProjection_ker_eq_localOrbitTangent
end CannasHarness.Chapter29ActualFacetVertexNativeVertical
