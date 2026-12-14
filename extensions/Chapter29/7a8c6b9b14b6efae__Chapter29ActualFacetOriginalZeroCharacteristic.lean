import CannasHarness.Chapter29ActualFacetNativeOrbitFundamental
import CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexActiveSpan
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
open CannasHarness.Chapter29ActualFacetNativePeriodKernel
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetNativeOrbitFundamental

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "N" => facetNormalKernel A
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Ez" => facetZeroModel A
local notation "Q" => facetQuotient A
local notation "Mark" => FacetQuotientVertexMark A
local notation "Eh(" m ")" => CircleProductModel (facetPhysicalInactive A (m).vertex)
local notation "HA(" m ")" => facetKernelNativeChartedSpace A (m).vertex (m).dual
local notation "Ih(" m ")" => 𝓘(ℝ,Eh(m))
local notation "Ip" => 𝓘(ℝ,N)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Per" => facetPeriodKernelMap A
local notation "Action" => facetOriginalNativeOrbitMap A
local notation "π" => facetActualOrbitProject A

/-- Actual real normal map onto at any true vertex, since a single facet
coordinate gives its genuine normal and the entire active family spans. -/
theorem facetRealNormalLinear_onto_of_vertex (m : Mark) : Surjective (facetRealNormalLinear A) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← facetVertex_active_span_eq_top A m.vertex m.isVertex]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let a : ↥A.indices → ℝ := Pi.single i.val 1
  refine ⟨a,?_⟩
  change (∑ j, a j • realRow (A.rows j.val)) = _
  simp [a,Pi.single_apply,ite_smul]

/-- Rank-nullity for that literal map and the true active/inactive split
give the rank of the actual real normal kernel, without assuming a Lie
algebra identification or replacing the monomial kernel. -/
theorem facetNormalKernel_finrank_eq_inactive (m : Mark) :
    finrank ℝ N = finrank ℝ Eh(m) := by
  classical
  have hr := (facetRealNormalLinear A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (facetRealNormalLinear_onto_of_vertex A m),finrank_top,
    Module.finrank_pi,Module.finrank_pi] at hr
  have hc := Fintype.card_congr (Equiv.sumCompl
    (fun i : ↥A.indices ↦ m.vertex (realRow (A.rows i.val)) = A.bounds i.val))
  rw [Fintype.card_sum] at hc
  change Fintype.card (facetPhysicalActive A m.vertex) +
    Fintype.card (facetPhysicalInactive A m.vertex) = Fintype.card ↥A.indices at hc
  rw [facetVertex_active_card_of_integerReadouts A m.vertex m.isVertex
    (facetIntegralDual_readouts A m.vertex m.dual)] at hc
  have hE : finrank ℝ Eh(m) = Fintype.card (facetPhysicalInactive A m.vertex) := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [hE]
  change Fintype.card K + finrank ℝ N = Fintype.card ↥A.indices at hr
  exact Nat.add_left_cancel (hr.trans hc.symm)

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Lin" => facetZeroNativeTangentEquiv A hP VI
local notation "Inc" => facetZeroAmbientInclusion A

include hP hInt in
/-- Every actual native H-tangent is realized by an actual original period
curve. Injectivity follows from the genuine derivative and contraction
at a regular zero, while onto uses the derived equality of real ranks. -/
theorem facetPeriodKernelMap_mfderiv_surjective (m : Mark) (x : Z) :
    letI := HA(m)
    Surjective (mfderiv Ip Ih(m) Per (0 : N)) := by
  letI := HA(m)
  letI := ZA
  let dP : N →L[ℝ] Eh(m) := mfderiv Ip Ih(m) Per (0 : N)
  let dO : Eh(m) →L[ℝ] Ez := mfderiv Ih(m) Iz (Action x) (1 : H)
  have hG := facetPeriodFundamental_injective_of_onto A x.val (facetAllNativeZeroJet_onto A hP VI x)
  have hInj : Injective dP := by
    intro a b hab
    apply hG
    have ha := facetOriginalOrbit_period_mfderiv_readout A hP hInt m x a
    have hb := facetOriginalOrbit_period_mfderiv_readout A hP hInt m x b
    change (Lin x (dO (dP a))).val = _ at ha
    change (Lin x (dO (dP b))).val = _ at hb
    rw [hab] at ha
    exact ha.symm.trans hb
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (facetNormalKernel_finrank_eq_inactive A m) (f := dP.toLinearMap)).mp hInj

/-- Literally pull back the normalized ambient bilinear tensor by the
actual native inclusion derivative; the carrier is the existing Z atlas. -/
def facetZeroNativeBookRestrictedBilinear (x : Z) : Ez →L[ℝ] Ez →L[ℝ] ℝ := by
  letI := ZA
  let j : Ez →L[ℝ] E := mfderiv Iz Ia Inc x
  exact ((ContinuousLinearMap.precompR Ez ((facetBookAmbientTensorCLM A).comp j)).flip) j

theorem facetZeroNativeBookRestrictedBilinear_pullback (x : Z) (u w : Ez) :
    letI := ZA
    facetZeroNativeBookRestrictedBilinear A hP hInt x u w =
      facetBookAmbientTensorCLM A (mfderiv Iz Ia Inc x u) (mfderiv Iz Ia Inc x w) := rfl

theorem facetZeroNativeBookRestrictedBilinear_readout (x : Z) (u w : Ez) :
    letI := ZA
    facetZeroNativeBookRestrictedBilinear A hP hInt x u w =
      facetBookAmbientTensorCLM A (Lin x u).val (Lin x w).val := by
  letI := ZA
  rw [facetZeroNativeBookRestrictedBilinear_pullback]
  have hu := DFunLike.congr_fun (facetZeroAmbientInclusion_mfderiv_readout A hP VI x) u
  have hw := DFunLike.congr_fun (facetZeroAmbientInclusion_mfderiv_readout A hP VI x) w
  change mfderiv Iz Ia Inc x u = (Lin x u).val at hu
  change mfderiv Iz Ia Inc x w = (Lin x w).val at hw
  rw [hu,hw]

theorem facetZeroNativeBookRestrictedBilinear_eq_bookTensor (x : Z) (u w : Ez) :
    facetZeroNativeBookRestrictedBilinear A hP hInt x u w =
      facetZeroNativeBookTangentTensor A hP VI x u w := by
  letI := ZA
  rw [facetZeroNativeBookRestrictedBilinear_readout,facetBookAmbientTensorCLM_eval]
  rfl

/-- Radical of the actual book-normalized restriction, as a linear submodule of
the native tangent. Alternation follows from the actual ambient tensor. -/
abbrev facetZeroNativeBookRadical (x : Z) : Submodule ℝ Ez :=
  (facetZeroNativeBookRestrictedBilinear A hP hInt x).ker

theorem facetZeroNativeBookRadical_mem_iff (x : Z) (u : Ez) :
    u ∈ facetZeroNativeBookRadical A hP hInt x ↔
      ∀ w : Ez, facetZeroNativeBookTangentTensor A hP VI x u w = 0 := by
  change (facetZeroNativeBookRestrictedBilinear A hP hInt x u = 0) ↔ _
  constructor
  · intro h w
    exact (facetZeroNativeBookRestrictedBilinear_eq_bookTensor A hP hInt x u w).symm.trans
      (DFunLike.congr_fun h w)
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    exact (facetZeroNativeBookRestrictedBilinear_eq_bookTensor A hP hInt x u w).trans (h w)

theorem facetZeroNativeBookRadical_mem_iff_phase (x : Z) (u : Ez) :
    letI := ZA
    u ∈ facetZeroNativeBookRadical A hP hInt x ↔
      ∃ a : N, facetPeriodFundamentalLinear A x.val a = (Lin x u).val := by
  letI := ZA
  rw [← facetBookAmbient_annihilates_level_iff A x.val (Lin x u).val
    (facetAllNativeZeroJet_onto A hP VI x)]
  change (facetZeroNativeBookRestrictedBilinear A hP hInt x u = 0) ↔ _
  constructor
  · intro h w
    obtain ⟨w',hw'⟩ := (Lin x).surjective w
    rw [← hw',← facetZeroNativeBookRestrictedBilinear_readout A hP hInt]
    exact DFunLike.congr_fun h w'
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    exact (facetZeroNativeBookRestrictedBilinear_readout A hP hInt x u w).trans (h (Lin x w))

/-- The original zero-fibre form's full radical equals the tangent
image of its own native monomial kernel orbit, not a modeled orbit. -/
theorem facetZeroNativeBookRadical_eq_originalOrbitTangent (m : Mark) (x : Z) :
    letI := ZA
    letI := HA(m)
    facetZeroNativeBookRadical A hP hInt x = (mfderiv Ih(m) Iz (Action x) (1 : H)).range := by
  letI := ZA
  letI := HA(m)
  let dP : N →L[ℝ] Eh(m) := mfderiv Ip Ih(m) Per (0 : N)
  let dO : Eh(m) →L[ℝ] Ez := mfderiv Ih(m) Iz (Action x) (1 : H)
  have hRead (a : N) : (Lin x (dO (dP a))).val = facetPeriodFundamentalLinear A x.val a :=
    facetOriginalOrbit_period_mfderiv_readout A hP hInt m x a
  ext u
  change u ∈ facetZeroNativeBookRadical A hP hInt x ↔ u ∈ dO.range
  rw [facetZeroNativeBookRadical_mem_iff_phase]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨dP a,(Lin x).injective (Subtype.ext ((hRead a).trans ha))⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := facetPeriodKernelMap_mfderiv_surjective A hP hInt m x b
    change dP a = b at ha
    exact ⟨a,ha ▸ (hRead a).symm⟩

/-- The same original quotient projection kills exactly the radical of
the original restricted two-tensor, at every actual zero-fibre point. -/
theorem facetZeroNativeBookRadical_eq_quotientVertical (x : Z) :
    letI := ZA
    letI := QA
    facetZeroNativeBookRadical A hP hInt x = (mfderiv Iz Iq π x).ker := by
  letI := ZA
  letI := QA
  let m := facetQuotientActualMarkAt A hP hInt (π x)
  exact (facetZeroNativeBookRadical_eq_originalOrbitTangent A hP hInt m x).trans
    (facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent A hP hInt x).symm

#print axioms facetRealNormalLinear_onto_of_vertex
#print axioms facetNormalKernel_finrank_eq_inactive
#print axioms facetPeriodKernelMap_mfderiv_surjective
#print axioms facetZeroNativeBookRestrictedBilinear_pullback
#print axioms facetZeroNativeBookRestrictedBilinear_readout
#print axioms facetZeroNativeBookRestrictedBilinear_eq_bookTensor
#print axioms facetZeroNativeBookRadical_mem_iff
#print axioms facetZeroNativeBookRadical_mem_iff_phase
#print axioms facetZeroNativeBookRadical_eq_originalOrbitTangent
#print axioms facetZeroNativeBookRadical_eq_quotientVertical
end CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
