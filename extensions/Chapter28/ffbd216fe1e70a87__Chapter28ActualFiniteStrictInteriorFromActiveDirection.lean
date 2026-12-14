import CannasHarness.Chapter29FiniteFacetSupportPolar
import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Module
namespace CannasHarness.Chapter28ActualFiniteStrictInteriorFromActiveDirection
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {F E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strictness in every literal finite row yields an ambient open
neighborhood in the actual polytope. No old interior hypothesis or
full-dimensional affine hull is required. -/
theorem actualFiniteHalfspace_strict_mem_interior
    (ν : F → E) (bound : F → ℝ) (rows : Finset F) (x : E →L[ℝ] ℝ)
    (hx : ∀ i ∈ rows, x (ν i) < bound i) :
    x ∈ interior (finiteHalfspacePolytope ν bound rows) := by
  let U : Set (E →L[ℝ] ℝ) := ⋂ i ∈ rows, {y | y (ν i) < bound i}
  have hU : IsOpen U := isOpen_biInter_finset (fun i _ ↦
    isOpen_lt (ContinuousLinearMap.apply ℝ ℝ (ν i)).continuous continuous_const)
  have hxu : x ∈ U := by
    simpa only [U,mem_iInter,mem_setOf_eq] using hx
  have hUp : U ⊆ finiteHalfspacePolytope ν bound rows := by
    intro y hy i hi
    have hh : ∀ i ∈ rows, y (ν i) < bound i := by
      simpa only [U,mem_iInter,mem_setOf_eq] using hy
    exact (hh i hi).le
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hU.mem_nhds hxu) hUp)

/-- Move on the actual inward ray from an actual attained point.
For active rows the direction is strictly negative. For every
inactive row the same point is the midpoint of the strict initial
point and the feasible doubled-time point, so strictness is
preserved there as well. All strict ray points belong to the
literal ambient interior of the original finite half-space set. -/
theorem actualFiniteHalfspace_inwardRay_strict_interior
    (ν : F → E) (bound : F → ℝ) (rows : Finset F) (x d : E →L[ℝ] ℝ)
    (hx : x ∈ finiteHalfspacePolytope ν bound rows)
    (hd : ∀ i ∈ rows, x (ν i) = bound i → d (ν i) < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r,
      x + t • d ∈ interior (finiteHalfspacePolytope ν bound rows) ∧
        ∀ i ∈ rows, (x + t • d) (ν i) < bound i := by
  obtain ⟨s,hs,hS⟩ := nativeFiniteFeasibleDirection ν bound rows x d hx
    (fun i hi he ↦ (hd i hi he).le)
  refine ⟨s / 2,by linarith,?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  have htS : t < s / 2 := ht.2
  have ht2 : 2 * t ∈ Ico 0 s := ⟨by linarith,by linarith⟩
  have h2 := hS (2 * t) ht2
  have hStrict (i : F) (hi : i ∈ rows) : (x + t • d) (ν i) < bound i := by
    change x (ν i) + t * d (ν i) < bound i
    by_cases he : x (ν i) = bound i
    · rw [he]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht0 (hd i hi he))
    · have hOne : x (ν i) < bound i := lt_of_le_of_ne (hx i hi) he
      have hTwo : x (ν i) + (2 * t) * d (ν i) ≤ bound i := h2 i hi
      calc
        x (ν i) + t * d (ν i) = (x (ν i) + (x (ν i) + (2 * t) * d (ν i))) / 2 := by ring
        _ < bound i := by linarith
  exact ⟨actualFiniteHalfspace_strict_mem_interior ν bound rows _ hStrict,hStrict⟩

#print axioms actualFiniteHalfspace_strict_mem_interior
#print axioms actualFiniteHalfspace_inwardRay_strict_interior
end CannasHarness.Chapter28ActualFiniteStrictInteriorFromActiveDirection
