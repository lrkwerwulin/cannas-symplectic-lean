import CannasHarness.Chapter29ActualFacetKernelInactiveTorus
import CannasHarness.Chapter29ActualFacetZeroPhysicalReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveSpan
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (D : FacetVertexIntegralDual A v)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "Z" => facetLevel A

/-- The complete active labels at the actual extreme vertex give a real
basis of the original period directions, with independence supplied by
the exact same simultaneous integer dual and spanning by extremality. -/
def facetVertexOriginalRealBasis : Basis J ℝ (K → ℝ) :=
  Basis.mk (facetActive_realIndependent_of_readouts A v (facetIntegralDual_readouts A v D))
    (facetVertex_active_span_eq_top A v hv).ge

local notation "B" => facetVertexOriginalRealBasis A v hv D

theorem facetVertexOriginalRealBasis_col (i : J) :
    B i = realRow (A.rows i.val.val) :=
  Basis.mk_apply _ _ i

/-- Solve for the actual physical covector with prescribed active complex
slots. This is literally affine in their half squared radii. No branch
in the argument or positivity assumption on any active slot is used. -/
def facetVertexAffineCovector (u : U) : V :=
  ∑ i : J, (A.bounds i.val.val - Complex.normSq (u i) / 2) •
    ((facetVertexOriginalRealBasis A v hv D).coord i).toContinuousLinearMap

theorem facetVertexAffineCovector_active (u : U) (i : J) :
    facetVertexAffineCovector A v hv D u (realRow (A.rows i.val.val)) =
      A.bounds i.val.val - Complex.normSq (u i) / 2 := by
  classical
  rw [← facetVertexOriginalRealBasis_col A v hv D i]
  simp [facetVertexAffineCovector,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,mul_ite]

/-- The actual physical readout is unique already from the active
radii at this vertex, not from an externally selected covector. -/
theorem facetVertexAffineCovector_eq (u : U) (q : V)
    (hq : ∀ i : J, q (realRow (A.rows i.val.val)) =
      A.bounds i.val.val - Complex.normSq (u i) / 2) :
    facetVertexAffineCovector A v hv D u = q := by
  apply ContinuousLinearMap.ext
  intro e
  let q₀ := facetVertexAffineCovector A v hv D u
  have h : q₀.toLinearMap = q.toLinearMap := by
    apply LinearMap.ext_on_range (facetVertex_active_span_eq_top A v hv)
    intro i
    exact (facetVertexAffineCovector_active A v hv D u i).trans (hq i).symm
  exact DFunLike.congr_fun h e

theorem facetVertexAffineCovector_continuous : Continuous (facetVertexAffineCovector A v hv D) := by
  classical
  unfold facetVertexAffineCovector
  exact continuous_finsetSum _ (fun i _ ↦
    (continuous_const.sub ((Complex.continuous_normSq.comp (continuous_apply i)).div_const 2)).smul
      continuous_const)

/-- The genuine open active-coordinate base of this vertex window.
Only the original inactive inequalities must be strict. -/
def facetVertexRadialBase : Set U :=
  {u | ∀ i : J₀, facetVertexAffineCovector A v hv D u (realRow (A.rows i.val.val)) < A.bounds i.val.val}

theorem facetVertexRadialBase_isOpen : IsOpen (facetVertexRadialBase A v hv D) := by
  rw [show facetVertexRadialBase A v hv D =
      ⋂ i : J₀, {u : U | facetVertexAffineCovector A v hv D u (realRow (A.rows i.val.val)) <
        A.bounds i.val.val} from by ext u; simp [facetVertexRadialBase]]
  exact isOpen_iInter_of_finite (fun i ↦ isOpen_lt
    ((ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows i.val.val))).continuous.comp
      (facetVertexAffineCovector_continuous A v hv D)) continuous_const)

/-- Reading the true active coordinates of any point in the original
zero level gives the very same physical covector from the exact graph. -/
theorem facetVertexAffineCovector_at_level (z : Z) :
    facetVertexAffineCovector A v hv D (fun i : J ↦ z.val i.val) =
      facetPhysicalMomentAtZero A z := by
  apply facetVertexAffineCovector_eq
  intro i
  linarith [(facetPhysicalMomentAtZero_graph A z).2 i.val]

#print axioms facetVertexOriginalRealBasis_col
#print axioms facetVertexAffineCovector_active
#print axioms facetVertexAffineCovector_eq
#print axioms facetVertexAffineCovector_continuous
#print axioms facetVertexRadialBase_isOpen
#print axioms facetVertexAffineCovector_at_level
end CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
