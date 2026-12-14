import CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetPositiveStrictInterior
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "E" => (K → ℂ)
local notation "Z" => facetLevel A
local notation "Mark" => FacetQuotientVertexMark A
local notation "π" => facetActualOrbitProject A

/-- Strict inequalities for precisely the retained original facet labels. -/
def facetStrictPhysicalInterior : Set V :=
  {q | ∀ i : ↥A.indices, q (realRow (A.rows i.val)) < A.bounds i.val}

local notation "Strict" => facetStrictPhysicalInterior A

theorem facetStrictPhysicalInterior_isOpen : IsOpen Strict := by
  rw [show Strict = ⋂ i : ↥A.indices,
    {q : V | q (realRow (A.rows i.val)) < A.bounds i.val} from by
      ext q
      simp only [facetStrictPhysicalInterior,mem_setOf_eq,mem_iInter]]
  exact isOpen_iInter_of_finite (fun i ↦
    isOpen_lt (ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows i.val))).continuous
      continuous_const)

theorem facetStrictPhysicalInterior_subset_interior : Strict ⊆ interior P := by
  apply interior_maximal _ (facetStrictPhysicalInterior_isOpen A)
  intro q hq
  apply (Set.ext_iff.mp A.carrier q).mpr
  intro i hi
  exact (hq ⟨i,hi⟩).le

/-- Start at any actual vertex. Move all of its original active complex
slots by the same positive real number in its genuine open radial
source. The inactive bounds remain strict, not merely nonnegative. -/
theorem facetStrictPhysicalInterior_nonempty_of_mark (m : Mark) : Set.Nonempty Strict := by
  let L := facetQuotientComplexCoordinates A m
  let W := facetVertexRadialBase A m.vertex m.isVertex m.dual
  let r := facetVertexAffineCovector A m.vertex m.isVertex m.dual
  let U := facetPhysicalActive A m.vertex → ℂ
  let f : ℝ → U := fun t _ ↦ (t : ℂ)
  have hf : Continuous f := continuous_pi (fun _ ↦ Complex.continuous_ofReal)
  have hW : IsOpen W := facetVertexRadialBase_isOpen A m.vertex m.isVertex m.dual
  have hz := facetActualVertexFixedChart_zero_mem_target A m
  change L.symm (0 : E) ∈ W at hz
  rw [map_zero] at hz
  have h0 : (0 : ℝ) ∈ f ⁻¹' W := by
    change f 0 ∈ W
    have he : f 0 = (0 : U) := funext fun _ ↦ Complex.ofReal_zero
    rwa [he]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hW.preimage hf) 0 h0
  let t : ℝ := ε / 2
  have ht : 0 < t := half_pos hε
  have htε : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    exact half_lt_self hε
  have hw : f t ∈ W := hball htε
  refine ⟨r (f t),?_⟩
  intro i
  by_cases hi : m.vertex (realRow (A.rows i.val)) = A.bounds i.val
  · let j : facetPhysicalActive A m.vertex := ⟨i,hi⟩
    have hj := facetVertexAffineCovector_active A m.vertex m.isVertex m.dual (f t) j
    change r (f t) (realRow (A.rows i.val)) = A.bounds i.val - Complex.normSq (t : ℂ) / 2 at hj
    have hp := Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr ht.ne')
    exact hj.trans_lt (sub_lt_self _ (half_pos hp))
  · exact hw ⟨i,hi⟩

variable (hP : IsCompact P)
local notation "μ" => facetActualResidualMoment A hP

/-- This is the canonical positive real square-root representative in
the same original affine level. Its actual moment reads the input
covector, and every retained complex coordinate is positive real. -/
theorem facetStrictPhysicalInterior_positive_level (q : V) (hq : q ∈ Strict) :
    ∃ z : Z, μ (π z) = q ∧
      ∀ i : ↥A.indices, 0 < (z.val i).re ∧ (z.val i).im = 0 := by
  have hm : q ∈ P := interior_subset (facetStrictPhysicalInterior_subset_interior A hq)
  let f := facetPhysicalSqrtRepresentative A q
  have hg := facetPhysicalSqrtRepresentative_graph A q hm
  let z : Z := ⟨f,facetFeasibleGraph_native_zero A f q hg⟩
  refine ⟨z,?_,?_⟩
  · exact (facetActualResidualMoment_project A hP z).trans
      (facetPhysicalMomentAtZero_eq_of_graph A hP z q hg)
  · intro i
    change 0 < (Real.sqrt (2 * (A.bounds i.val - q (realRow (A.rows i.val))))) ∧
      ((Real.sqrt (2 * (A.bounds i.val - q (realRow (A.rows i.val)))) : ℝ) : ℂ).im = 0
    exact ⟨Real.sqrt_pos.2 (mul_pos (by norm_num) (sub_pos.mpr (hq i))),Complex.ofReal_im _⟩

variable (hInt : FacetVertexActiveIntegerReadouts A)

include hP hInt in
theorem facetStrictPhysicalInterior_nonempty (hNe : P.Nonempty) : Set.Nonempty Strict := by
  obtain ⟨q,hq⟩ := hNe
  have hr : q ∈ range (facetPhysicalMomentAtZero A) := by
    rwa [facetPhysicalMomentAtZero_range A hP]
  obtain ⟨z,_⟩ := hr
  exact facetStrictPhysicalInterior_nonempty_of_mark A (facetQuotientActualMarkAt A hP hInt (π z))

include hInt in
theorem facetActualInteriorPositiveLevelPoint_exists (hNe : P.Nonempty) :
    ∃ q ∈ interior P, ∃ z : Z, μ (π z) = q ∧
      ∀ i : ↥A.indices, 0 < (z.val i).re ∧ (z.val i).im = 0 := by
  obtain ⟨q,hq⟩ := facetStrictPhysicalInterior_nonempty A hP hInt hNe
  exact ⟨q,facetStrictPhysicalInterior_subset_interior A hq,
    facetStrictPhysicalInterior_positive_level A hP q hq⟩

#print axioms facetStrictPhysicalInterior_isOpen
#print axioms facetStrictPhysicalInterior_subset_interior
#print axioms facetStrictPhysicalInterior_nonempty_of_mark
#print axioms facetStrictPhysicalInterior_positive_level
#print axioms facetStrictPhysicalInterior_nonempty
#print axioms facetActualInteriorPositiveLevelPoint_exists
end CannasHarness.Chapter29ActualFacetPositiveStrictInterior
