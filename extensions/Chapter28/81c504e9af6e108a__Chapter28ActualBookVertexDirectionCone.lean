import CannasHarness.Chapter28ActualBookCovectorEdgeDuality
import CannasHarness.Chapter29ActualPrimitiveFacetPresentation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

def actualBookActiveRows {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : Finset F := by
  classical
  exact A.indices.filter (fun f ↦ q (realRow (A.rows f)) = A.bounds f)

theorem mem_actualBookActiveRows {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) (f : F) :
    f ∈ actualBookActiveRows A q ↔ f ∈ A.indices ∧ q (realRow (A.rows f)) = A.bounds f := by
  classical
  exact Finset.mem_filter

/-- These are exactly the rays allowed by the active rows of the
very same original book polytope, before comparison to any coordinates. -/
def actualBookActiveDirectionCone {bookQ : Set V} (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : Set V :=
  finiteHalfspacePolytope (realRow ∘ A.rows) (fun _ ↦ 0) (actualBookActiveRows A q)

/-- The candidate in the same ambient cotangent coordinates, with
its rows the exact negative duals of the original integer edges. -/
def actualBookEdgeDirectionCone (B : Basis K ℤ Z) : Set V :=
  finiteHalfspacePolytope (fun i ↦ realRow (actualIntegerOutwardBasis B i))
    (fun _ ↦ 0) Finset.univ

private theorem smallPositiveStep {U : Set V} (hU : IsOpen U) (q d : V)
    (hq : q ∈ U) (r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ q + t • d ∈ U := by
  let f : ℝ → V := fun t ↦ q + t • d
  have hF : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hq
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.mp (hU.preimage hF) 0 h0
  let t : ℝ := min r ε / 2
  have ht : 0 < t := div_pos (lt_min hr hε) (by norm_num)
  have htr : t < r := lt_of_lt_of_le (half_lt_self (lt_min hr hε)) (min_le_left _ _)
  have htε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hr hε)) (min_le_right _ _)
  have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact htε
  exact ⟨t,ht,htr,hB hmem⟩

/-- From a literal same-polytope local normal germ, the two homogeneous
direction carriers are equal. Both implications use a genuine
positive step in the original book polytope. -/
theorem actualBookActiveDirectionCone_eq_edgeCone {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) (hq : q ∈ bookQ) (B : Basis K ℤ Z) (U : Set V) (hU : IsOpen U)
    (hqU : q ∈ U)
    (hGerm : ∀ x ∈ U, x ∈ bookQ ↔ ∀ i : K,
      x (realRow (actualIntegerOutwardBasis B i)) ≤ q (realRow (actualIntegerOutwardBasis B i))) :
    actualBookActiveDirectionCone A q = actualBookEdgeDirectionCone (n := n) B := by
  ext d
  constructor
  · intro hd
    have hFeasible : ∀ f ∈ A.indices, q ((realRow ∘ A.rows) f) = A.bounds f →
        d ((realRow ∘ A.rows) f) ≤ 0 := fun f hf he ↦
      hd f ((mem_actualBookActiveRows A q f).2 ⟨hf,he⟩)
    obtain ⟨r,hr,hRay⟩ := nativeFiniteFeasibleDirection (realRow ∘ A.rows) A.bounds A.indices
      q d (A.carrier ▸ hq) hFeasible
    obtain ⟨t,ht,htr,htU⟩ := smallPositiveStep hU q d hqU r hr
    have hQ : q + t • d ∈ bookQ := A.carrier.symm ▸ hRay t ⟨ht.le,htr⟩
    intro i _
    have hi := (hGerm _ htU).mp hQ i
    change q (realRow (actualIntegerOutwardBasis B i)) +
        t*d (realRow (actualIntegerOutwardBasis B i)) ≤ q (realRow (actualIntegerOutwardBasis B i)) at hi
    change d (realRow (actualIntegerOutwardBasis B i)) ≤ 0
    by_contra! hn
    linarith [mul_pos ht hn]
  · intro hd
    obtain ⟨t,ht,_,htU⟩ := smallPositiveStep hU q d hqU 1 (by norm_num)
    have hQ : q + t • d ∈ bookQ := (hGerm _ htU).mpr (fun i ↦ by
      change q (realRow (actualIntegerOutwardBasis B i)) +
        t*d (realRow (actualIntegerOutwardBasis B i)) ≤ q (realRow (actualIntegerOutwardBasis B i))
      have hi : d (realRow (actualIntegerOutwardBasis B i)) ≤ 0 :=
        hd i (Finset.mem_univ i)
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hi])
    intro f hf
    obtain ⟨hf',he⟩ := (mem_actualBookActiveRows A q f).mp hf
    have hfi := (A.carrier ▸ hQ) f hf'
    change q (realRow (A.rows f)) + t*d (realRow (A.rows f)) ≤ A.bounds f at hfi
    change d (realRow (A.rows f)) ≤ 0
    by_contra! hn
    linarith [mul_pos ht hn]

#print axioms mem_actualBookActiveRows
#print axioms actualBookActiveDirectionCone_eq_edgeCone
end CannasHarness.Chapter28ActualBookVertexDirectionCone
