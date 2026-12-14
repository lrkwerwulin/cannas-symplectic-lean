import CannasHarness.Chapter29ActualFacetRealizationRelabeling
import Mathlib.Data.Int.GCD

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetPrimitiveIntegerReadout
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRealizationRelabeling

private theorem finite_integer_bezout (K : Type) (a : K → ℤ) (s : Finset K) :
    ∃ (d : ℤ) (u : K → ℤ), (∀ i ∈ s, d ∣ a i) ∧ d = ∑ j ∈ s, a j * u j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c,w,hw,e⟩ := ih
    let d : ℤ := (Int.gcd (a i) c : ℤ)
    let a₀ := Int.gcdA (a i) c
    let b₀ := Int.gcdB (a i) c
    let u : K → ℤ := fun j ↦ if j = i then a₀ else w j * b₀
    refine ⟨d,u,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · subst j
        exact Int.gcd_dvd_left (a i) c
      · exact (Int.gcd_dvd_right (a i) c).trans (hw j hj)
    · have hSum : (∑ j ∈ s, a j * u j) = (∑ j ∈ s, a j * w j) * b₀ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [u,hne,mul_assoc]
      have hI : u i = a₀ := by simp [u]
      rw [Finset.sum_insert hi,hI,hSum,←e]
      exact Int.gcd_eq_gcd_ab (a i) c

/-- Exact equivalence between the integer nondivisibility formulation
used by the original standard-period construction and literal
integer unit readout on the same finite ambient row. -/
theorem facetIntegerPrimitive_iff_unitReadout {K : Type} [Fintype K] (a : K → ℤ) :
    (∀ (m : ℤ) (u : K → ℤ), a = m • u → IsUnit m) ↔ HasUnitReadout a := by
  constructor
  · intro h
    obtain ⟨d,w,hw,he⟩ := finite_integer_bezout K a Finset.univ
    choose v hv using (fun i ↦ hw i (Finset.mem_univ i))
    have hf : a = d • v := by
      funext i
      rw [hv i]
      change d * v i = d • v i
      rfl
    obtain ⟨c,hc⟩ := isUnit_iff_dvd_one.mp (h d v hf)
    refine ⟨fun i ↦ w i * c,?_⟩
    calc
      (∑ i, a i * (w i * c)) = (∑ i, a i * w i) * c := by
        rw [Finset.sum_mul]
        simp only [mul_assoc]
      _ = 1 := by rw [←he,←hc]
  · rintro ⟨v,hv⟩ m w rfl
    apply isUnit_iff_dvd_one.mpr
    refine ⟨∑ i, w i * v i,?_⟩
    rw [←hv,Finset.mul_sum]
    simp [mul_assoc]

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}

/-- At the source boundary the legacy selected finite-H input can
be given by its literal integer rows, exact bounds, true carrier and
one actual violation witness per retained row. There is no new
Bézout assumption once signed primitive divisibility is given. -/
def facetPresentationOfSelectedIntegerRows
    (s : Finset J) (rows : J → K → ℤ) (bounds : J → ℝ)
    (hP : P = finiteHalfspacePolytope (realRow ∘ rows) bounds s)
    (hWitness : ∀ i ∈ s, ∃ y : (K → ℝ) →L[ℝ] ℝ,
      bounds i < y (realRow (rows i)) ∧ ∀ j ∈ s, j ≠ i → y (realRow (rows j)) ≤ bounds j)
    (hPrim : ∀ i ∈ s, ∀ (m : ℤ) (v : K → ℤ), rows i = m • v → IsUnit m) :
    ActualPrimitiveFacetPresentation K J P :=
  ⟨s,rows,bounds,hP,hWitness,
    fun i hi ↦ (facetIntegerPrimitive_iff_unitReadout (rows i)).mp (hPrim i hi)⟩

theorem exists_facetRealizationRelabeling_of_literal_selected_rows
    (A : ActualPrimitiveFacetPresentation K I P) (hx : (interior P).Nonempty)
    (s : Finset J) (rows : J → K → ℤ) (bounds : J → ℝ)
    (hP : P = finiteHalfspacePolytope (realRow ∘ rows) bounds s)
    (hWitness : ∀ i ∈ s, ∃ y : (K → ℝ) →L[ℝ] ℝ,
      bounds i < y (realRow (rows i)) ∧ ∀ j ∈ s, j ≠ i → y (realRow (rows j)) ≤ bounds j)
    (hPrim : ∀ i ∈ s, ∀ (m : ℤ) (v : K → ℤ), rows i = m • v → IsUnit m) :
    Nonempty (FacetRealizationRelabeling A
      (facetPresentationOfSelectedIntegerRows s rows bounds hP hWitness hPrim)) :=
  exists_facetRealizationRelabeling A _ hx

#print axioms facetIntegerPrimitive_iff_unitReadout
#print axioms facetPresentationOfSelectedIntegerRows
#print axioms exists_facetRealizationRelabeling_of_literal_selected_rows
end CannasHarness.Chapter29ActualFacetPrimitiveIntegerReadout
