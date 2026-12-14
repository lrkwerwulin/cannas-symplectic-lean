import CannasHarness.Chapter14ActualDifferentiatedTailType
import CannasHarness.Chapter14ActualComplexAltSignedExterior
import Mathlib.Data.Fin.Embedding

/-!
# Exactly the two allowed types after signed omission

On a genuine typed tuple, deleting index i removes precisely i from the
positive-index set when it is positive. A tail of type p therefore can
contribute to the exact signed exterior only on positive counts p or p+1.
The actual AQ projections detect those counts on their genuine basis.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1170000
noncomputable section

open Module Filter
open scoped TensorProduct ContDiff BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section Omission
variable {k : ℕ}

def cxOmittedPositiveSlots (s : Finset (Fin (k+1))) (i : Fin (k+1)) : Finset (Fin k) :=
  Finset.univ.filter (fun j => i.succAbove j ∈ s)

theorem cx_omitted_positive_slots_map (s : Finset (Fin (k+1))) (i : Fin (k+1)) :
    (cxOmittedPositiveSlots s i).map i.succAboveEmb = s.erase i := by
  ext j
  constructor
  · intro hj
    rcases Finset.mem_map.mp hj with ⟨t,ht,rfl⟩
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i t, (Finset.mem_filter.mp ht).2⟩
  · intro hj
    obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hji
    exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjs⟩, rfl⟩

theorem cx_omitted_positive_slots_card (s : Finset (Fin (k+1))) (i : Fin (k+1)) :
    (cxOmittedPositiveSlots s i).card = if i ∈ s then s.card-1 else s.card := by
  have h := congrArg Finset.card (cx_omitted_positive_slots_map s i)
  rw [Finset.card_map] at h
  by_cases hi : i ∈ s
  · rw [if_pos hi, ← Finset.card_erase_of_mem hi]
    exact h
  · rw [if_neg hi]
    rwa [Finset.erase_eq_of_notMem hi] at h

theorem cx_omitted_positive_wrong_count (s : Finset (Fin (k+1))) (i : Fin (k+1))
    (p : Fin (k+1)) (h₀ : s.card ≠ p.val) (h₁ : s.card ≠ p.val+1) :
    (cxOmittedPositiveSlots s i).card ≠ p.val := by
  rw [cx_omitted_positive_slots_card]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  · rwa [if_neg hi]

end Omission

section TypeSupport
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)
    {κ : Type*} [Fintype κ] {k : ℕ}

include hJ in
theorem cx_actual_signed_exterior_wrong_two_counts (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p)
    (v : Fin (k+1) → Cx E) (s : Finset (Fin (k+1)))
    (hp : ∀ i ∈ s, v i ∈ cxType (cxExtend E J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, v i ∈ cxType (cxExtend E J.toLinearMap) (-Complex.I))
    (h₀ : s.card ≠ p.val) (h₁ : s.card ≠ p.val+1) :
    cxActualLocalSignedExterior b w x v = 0 := by
  rw [cx_actual_local_signed_exterior_eval]
  apply Finset.sum_eq_zero
  intro i _
  let t := cxOmittedPositiveSlots s i
  have hpos (j : Fin k) (hj : j ∈ t) :
      v (i.succAbove j) ∈ cxType (cxExtend E J.toLinearMap) Complex.I :=
    hp (i.succAbove j) (Finset.mem_filter.mp hj).2
  have hneg (j : Fin k) (hj : j ∉ t) :
      v (i.succAbove j) ∈ cxType (cxExtend E J.toLinearMap) (-Complex.I) :=
    hn (i.succAbove j) (fun hh => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hz := cx_native_exact_grade_wrong_count E J p (fun j => v (i.succAbove j))
    t hpos hneg (cx_omitted_positive_wrong_count s i p h₀ h₁)
    (cx_actual_derivative_complex_tail_grade E J hJ b p w x hx ht (v i))
  rw [hz, mul_zero]

omit [Fintype κ] in
theorem cx_actual_type_projection_zero_from_matching_tuples {n : ℕ} (r : Fin (n+1))
    (w : ActualAlt (Fin n) (Cx E))
    (h : ∀ (v : Fin n → Cx E) (s : Finset (Fin n)),
      (∀ i ∈ s, v i ∈ cxType (cxExtend E J.toLinearMap) Complex.I) →
      (∀ i ∉ s, v i ∈ cxType (cxExtend E J.toLinearMap) (-Complex.I)) →
      s.card = r.val → w v = 0) :
    cxNativeTypeProjection E J hJ r w = 0 := by
  letI := cx_actual_finite_complexification E
  let b := Basis.ofVectorSpace ℂ (PosTensorTan E J)
  let c := Basis.ofVectorSpace ℂ (NegTensorTan E J)
  let B := cxNativeJoinedBasis E J hJ b c
  apply cx_alt_eq_of_basis_tuple_eval B
  intro u
  let v := fun i => B (u i)
  let s := cxWordPositiveSlots u
  have hp := cx_native_joined_tuple_pos E J hJ b c u
  have hn := cx_native_joined_tuple_neg E J hJ b c u
  change cxNativeTypeProjection E J hJ r w v = 0
  rw [cx_native_type_projection_apply]
  by_cases hr : s.card = r.val
  · rw [cx_native_projected_grade_matches_true_type_tuple E J n hJ w r v s hr hp hn,
      h v s hp hn hr]
  · exact cx_native_exact_grade_wrong_count E J r v s hp hn hr
      (cxNativeGradeDecomposition E J n hJ w r).property

theorem cx_actual_signed_exterior_other_projections_zero (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p)
    (r : Fin (k+2)) (hr₀ : r.val ≠ p.val) (hr₁ : r.val ≠ p.val+1) :
    cxNativeTypeProjection E J hJ r (cxActualLocalSignedExterior b w x) = 0 := by
  apply cx_actual_type_projection_zero_from_matching_tuples E J hJ r
  intro v s hp hn hs
  apply cx_actual_signed_exterior_wrong_two_counts E J hJ b p w x hx ht v s hp hn
  · rwa [hs]
  · rwa [hs]

theorem cx_actual_signed_exterior_is_sum_of_two_projections (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p) :
    let d := cxActualLocalSignedExterior b w x
    d = cxNativeTypeProjection E J hJ p.castSucc d + cxNativeTypeProjection E J hJ p.succ d := by
  let d := cxActualLocalSignedExterior b w x
  let P (r : Fin (k+2)) := cxNativeTypeProjection E J hJ r d
  let t : Finset (Fin (k+2)) := {p.castSucc, p.succ}
  have hp : p.castSucc ≠ p.succ := by
    intro he
    have hh := congrArg Fin.val he
    change p.val = p.val+1 at hh
    omega
  have hz (r : Fin (k+2)) (_ : r ∈ (Finset.univ : Finset (Fin (k+2)))) (hr : r ∉ t) : P r = 0 := by
    apply cx_actual_signed_exterior_other_projections_zero E J hJ b p w x hx ht r
    · intro h
      have he : r = p.castSucc := Fin.ext h
      apply hr
      change r ∈ ({p.castSucc,p.succ} : Finset (Fin (k+2)))
      rw [he]
      exact Finset.mem_insert_self _ _
    · intro h
      have he : r = p.succ := Fin.ext h
      apply hr
      change r ∈ ({p.castSucc,p.succ} : Finset (Fin (k+2)))
      rw [he]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hs : (∑ r ∈ t, P r) = ∑ r, P r :=
    Finset.sum_subset (Finset.subset_univ t) hz
  change d = P p.castSucc + P p.succ
  calc
    d = ∑ r, P r := (cx_native_grade_decomposition_recovers E J (k+1) hJ d).symm
    _ = ∑ r ∈ t, P r := hs.symm
    _ = _ := by simp [t, Finset.sum_insert, hp]

end TypeSupport

#print axioms cxOmittedPositiveSlots
#print axioms cx_omitted_positive_slots_map
#print axioms cx_omitted_positive_slots_card
#print axioms cx_omitted_positive_wrong_count
#print axioms cx_actual_signed_exterior_wrong_two_counts
#print axioms cx_actual_type_projection_zero_from_matching_tuples
#print axioms cx_actual_signed_exterior_other_projections_zero
#print axioms cx_actual_signed_exterior_is_sum_of_two_projections

end CannasHarness.Chapter14ActualComplexification
