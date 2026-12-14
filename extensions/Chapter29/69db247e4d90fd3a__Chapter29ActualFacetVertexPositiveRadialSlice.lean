import CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "Z" => facetLevel A
local notation "G" => (↥A.indices → Circle)

/-- Actual open zero-level window: only phases on the vertex's own
inactive retained labels are required to be nonzero. -/
def facetVertexLevelWindow : Set Z :=
  {z | ∀ i : J₀, z.val i.val ≠ 0}

local notation "Win" => (facetVertexLevelWindow A v : Set Z)

theorem facetVertexLevelWindow_isOpen : IsOpen Win := by
  rw [show Win = ⋂ i : J₀, {z : Z | z.val i.val ≠ 0} from by
    ext z
    simp [facetVertexLevelWindow]]
  exact isOpen_iInter_of_finite (fun i ↦
    isOpen_ne_fun ((continuous_apply i.val).comp continuous_subtype_val) continuous_const)

theorem facetVertexLevelWindow_rotation (g : G) (z : Z) (hz : z ∈ Win) :
    facetLevelRotation A g z ∈ Win := by
  intro i
  change ((g i.val : Circle) : ℂ) * z.val i.val ≠ 0
  exact mul_ne_zero (Circle.coe_ne_zero _) (hz i)

/-- The literal original vertex windows cover the same zero level.
The actual active face selects a vertex containing all of a point's
collapsed coordinates, so no arbitrary new open-cover witness is needed. -/
theorem facetVertexLevelWindow_cover (hP : IsCompact P) (z : Z) :
    ∃ w ∈ P.extremePoints ℝ, z ∈ facetVertexLevelWindow A w := by
  let q := facetPhysicalMomentAtZero A z
  have hq := facetPhysicalMomentAtZero_graph A z
  obtain ⟨w,hw,m,hm⟩ := facetActualActiveEmbedding_to_original_vertex A hP q hq.1
  refine ⟨w,hw,?_⟩
  intro i hz
  have ha := (facetFeasibleGraph_zero_coordinate A z.val q hq i.val).mp hz
  let j : facetPhysicalActive A q := ⟨i.val,ha⟩
  apply i.property
  have h := (m j).property
  change w (realRow (A.rows (m j).val.val)) = A.bounds (m j).val.val at h
  rw [hm j] at h
  exact h

variable (hv : v ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v)
local notation "W" => facetVertexRadialBase A v hv D
local notation "Q" => facetVertexAffineCovector A v hv D

/-- The prescribed inactive modulus is a genuine positive real square
root on the real affine active-coordinate base. -/
def facetVertexInactiveRadius (u : U) (i : J₀) : ℝ :=
  Real.sqrt (2 * (A.bounds i.val.val - Q u (realRow (A.rows i.val.val))))

theorem facetVertexInactiveRadius_pos (u : W) (i : J₀) :
    0 < facetVertexInactiveRadius A v hv D u.val i :=
  Real.sqrt_pos.2 (mul_pos (by norm_num) (sub_pos.mpr (u.property i)))

theorem facetVertexInactiveRadius_continuous (i : J₀) :
    Continuous (fun u : U ↦ facetVertexInactiveRadius A v hv D u i) := by
  unfold facetVertexInactiveRadius
  exact Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub
    ((ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows i.val.val))).continuous.comp
      (facetVertexAffineCovector_continuous A v hv D))))

/-- Original retained complex tuple with the given active slots and
literal positive real coordinates on the inactive slots of the vertex. -/
def facetVertexRadialTuple (u : U) : ↥A.indices → ℂ := by
  classical
  exact fun i ↦ if hi : v (realRow (A.rows i.val)) = A.bounds i.val then u ⟨i,hi⟩
    else (facetVertexInactiveRadius A v hv D u ⟨i,hi⟩ : ℂ)

theorem facetVertexRadialTuple_active (u : U) (i : J) :
    facetVertexRadialTuple A v hv D u i.val = u i := by
  simp [facetVertexRadialTuple,i.property]

theorem facetVertexRadialTuple_inactive (u : U) (i : J₀) :
    facetVertexRadialTuple A v hv D u i.val =
      (facetVertexInactiveRadius A v hv D u i : ℂ) := by
  simp [facetVertexRadialTuple,i.property]

theorem facetVertexRadialTuple_continuous : Continuous (facetVertexRadialTuple A v hv D) := by
  apply continuous_pi
  intro i
  by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
  · have he (u : U) : facetVertexRadialTuple A v hv D u i = u (⟨i,hi⟩ : J) :=
      facetVertexRadialTuple_active A v hv D u ⟨i,hi⟩
    simp only [he]
    exact continuous_apply _
  · have he (u : U) : facetVertexRadialTuple A v hv D u i =
        (facetVertexInactiveRadius A v hv D u ⟨i,hi⟩ : ℂ) :=
      facetVertexRadialTuple_inactive A v hv D u ⟨i,hi⟩
    simp only [he]
    exact Complex.continuous_ofReal.comp (facetVertexInactiveRadius_continuous A v hv D ⟨i,hi⟩)

/-- The true section tuple satisfies the original affine radius
graph for the actual physical covector, hence the same zero relation. -/
theorem facetVertexRadialTuple_physicalGraph (u : W) :
    facetFeasibleCovectorGraph A (facetVertexRadialTuple A v hv D u.val) (Q u.val) := by
  have hR (i : ↥A.indices) : Complex.normSq (facetVertexRadialTuple A v hv D u.val i) =
      2 * (A.bounds i.val - Q u.val (realRow (A.rows i.val))) := by
    by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
    · let j : J := ⟨i,hi⟩
      rw [facetVertexRadialTuple_active A v hv D u.val j]
      linarith [facetVertexAffineCovector_active A v hv D u.val j]
    · let j : J₀ := ⟨i,hi⟩
      rw [facetVertexRadialTuple_inactive A v hv D u.val j,Complex.normSq_ofReal]
      have h : 0 ≤ 2 * (A.bounds i.val - Q u.val (realRow (A.rows i.val))) :=
        mul_nonneg (by norm_num) (sub_pos.mpr (u.property j)).le
      simpa only [facetVertexInactiveRadius,pow_two] using Real.sq_sqrt h
  have hc : Q u.val ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices := by
    intro i hi
    let j : ↥A.indices := ⟨i,hi⟩
    change Q u.val (realRow (A.rows j.val)) ≤ A.bounds j.val
    linarith [hR j,Complex.normSq_nonneg (facetVertexRadialTuple A v hv D u.val j)]
  exact ⟨(Set.ext_iff.mp A.carrier (Q u.val)).mpr hc,hR⟩

/-- This is a genuine section into the actual original zero-level open
window, with its inherited topology, not a modeled replacement. -/
def facetVertexPositiveSection (u : W) : Win :=
  ⟨⟨facetVertexRadialTuple A v hv D u.val,
    facetFeasibleGraph_native_zero A (facetVertexRadialTuple A v hv D u.val)
      (Q u.val) (facetVertexRadialTuple_physicalGraph A v hv D u)⟩,
    fun i ↦ by
      change facetVertexRadialTuple A v hv D u.val i.val ≠ 0
      rw [facetVertexRadialTuple_inactive A v hv D u.val i]
      exact Complex.ofReal_ne_zero.mpr (facetVertexInactiveRadius_pos A v hv D u i).ne'⟩

theorem facetVertexPositiveSection_continuous : Continuous (facetVertexPositiveSection A v hv D) :=
  continuous_induced_rng.2 (continuous_induced_rng.2
    ((facetVertexRadialTuple_continuous A v hv D).comp continuous_subtype_val))

/-- The active values of an original point in this vertex window
really satisfy the strict inactive conditions. -/
theorem facetVertexWindow_active_mem_base (z : Win) :
    (fun i : J ↦ z.val.val i.val) ∈ W := by
  intro i
  change Q (fun j : J ↦ z.val.val j.val) (realRow (A.rows i.val.val)) < A.bounds i.val.val
  rw [facetVertexAffineCovector_at_level A v hv D z.val]
  have hn := Complex.normSq_pos.mpr (z.property i)
  linarith [(facetPhysicalMomentAtZero_graph A z.val).2 i.val]

#print axioms facetVertexLevelWindow_isOpen
#print axioms facetVertexLevelWindow_rotation
#print axioms facetVertexLevelWindow_cover
#print axioms facetVertexInactiveRadius_pos
#print axioms facetVertexRadialTuple_physicalGraph
#print axioms facetVertexPositiveSection
#print axioms facetVertexPositiveSection_continuous
#print axioms facetVertexWindow_active_mem_base
end CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
