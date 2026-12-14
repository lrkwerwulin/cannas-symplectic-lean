import CannasHarness.Chapter29ActualFacetOriginalQuotientVertical

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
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
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexNativeVertical
open CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
open CannasHarness.Chapter29NativeOpenInclusionDifferential

namespace RawActualFacetOriginalQuotientVertical

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
  (m : FacetQuotientVertexMark A)

local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Ov" => facetQuotientChartOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Ih" => 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A m.vertex))
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "ZA" => facetZeroNativeChartedSpace A hP
  (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Mk" => (Quotient.mk (facetOrbitRel A) : Z → Q)

theorem raw_original_level_open_derivative_surjective (z : Lv) :
    letI := ZA
    Surjective (mfderiv Iz Iz (Subtype.val : Lv → Z) z) := by
  letI := ZA
  exact nativeOpenInclusion_mfderiv_surjective Iz Lv z

theorem raw_original_quotient_open_derivative_injective (x : Ov) :
    letI := QA
    Injective (mfderiv Iq Iq (Subtype.val : Ov → Q) x) := by
  letI := QA
  exact nativeOpenInclusion_mfderiv_injective Iq Ov x

theorem raw_local_kernel_is_true_orbit (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    (mfderiv Iz Iq (facetQuotientProjectedLevelWindowPoint A m : Lv → Ov) z).ker =
      (mfderiv Ih Iz (facetVertexNativeOrbitMap A m z) (1 : H)).range :=
  facetVertexNativeProjection_ker_eq_localOrbitTangent A m hP hInt z

theorem raw_literal_quotient_ambient_kernel (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    (mfderiv Iz Iq Mk z.val).ker =
      (mfderiv Ih Iz (fun g : H ↦ facetLevelRotation A g.val z.val) (1 : H)).range :=
  facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent_onWindow A hP hInt m z

theorem raw_presented_original_orbitDirections_killed (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    (mfderiv Iz Iq Mk z.val).comp
      (mfderiv Ih Iz (fun g : H ↦ facetLevelRotation A g.val z.val) (1 : H)) = 0 := by
  letI := ZA
  letI := QA
  letI := HA
  let d := mfderiv Iz Iq Mk z.val
  let o := mfderiv Ih Iz (fun g : H ↦ facetLevelRotation A g.val z.val) (1 : H)
  have h : d.ker = o.range := raw_literal_quotient_ambient_kernel A hP hInt m z
  apply ContinuousLinearMap.ext
  intro a
  have ha : o a ∈ o.range := ⟨a,rfl⟩
  have hker : o a ∈ d.ker := h.symm ▸ ha
  exact hker

theorem raw_literal_quotient_ambient_kernel_at_every_point (z : Z) :
    let m₀ := facetQuotientActualMarkAt A hP hInt (Mk z)
    letI := ZA
    letI := QA
    letI := facetKernelNativeChartedSpace A m₀.vertex m₀.dual
    (mfderiv Iz Iq Mk z).ker =
      (mfderiv 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A m₀.vertex)) Iz
        (fun g : H ↦ facetLevelRotation A g.val z) (1 : H)).range :=
  facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent A hP hInt z

#print axioms raw_original_level_open_derivative_surjective
#print axioms raw_original_quotient_open_derivative_injective
#print axioms raw_local_kernel_is_true_orbit
#print axioms raw_literal_quotient_ambient_kernel
#print axioms raw_presented_original_orbitDirections_killed
#print axioms raw_literal_quotient_ambient_kernel_at_every_point
end RawActualFacetOriginalQuotientVertical
