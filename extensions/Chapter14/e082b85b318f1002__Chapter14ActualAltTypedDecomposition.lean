import CannasHarness.Chapter14ActualAltTypedBasisGrouping

/-!
# Actual pointwise all-degree decomposition into the exact signed wedges

The signed AP wedge spans are transported to one real native tangent's
literal complexification and the same Fin k argument index. All forms
split by the actual finite determinant expansion. Evaluating on true
kernel tuples isolates precisely the matching type and proves uniqueness.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open scoped BigOperators
open Module
namespace CannasHarness.Chapter14ActualComplexification

section Detection
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V)

theorem cx_native_exact_grade_wrong_count {k : ℕ} (p : Fin (k+1))
    (x : Fin k → Cx V) (s : Finset (Fin k))
    (hp : ∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I))
    (hs : s.card ≠ p.val) {w : ActualAlt (Fin k) (Cx V)}
    (hw : w ∈ cxNativeExactGrade V J p) : w x = 0 := by
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hw
  let E := cxGradeSlotsEquiv p
  let t := s.map E.symm.toEmbedding
  have hm (i : sumTypeSlots p.val (k-p.val)) : i ∈ t ↔ E i ∈ s := by
    constructor
    · intro hi
      rcases Finset.mem_map.mp hi with ⟨j,hj,rfl⟩
      simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hj
    · intro hi
      exact Finset.mem_map.mpr ⟨E i, hi, E.symm_apply_apply i⟩
  change u (x ∘ E) = 0
  apply cx_native_mixed_span_wrong_count V J (x ∘ E) t _ _ _ hu
  · intro i hi
    exact hp _ ((hm i).mp hi)
  · intro i hi
    exact hn _ (fun h => hi ((hm i).mpr h))
  · change (s.map E.symm.toEmbedding).card ≠ p.val
    rw [Finset.card_map]
    exact hs

variable (hJ : ∀ z, J (J z) = -z)

omit [FiniteDimensional ℝ V] in
theorem cx_native_joined_tuple_pos {k : ℕ} {P N : Type*}
    (b : Basis P ℂ (PosTensorTan V J)) (c : Basis N ℂ (NegTensorTan V J))
    (u : Fin k → P ⊕ N) (i : Fin k) (hi : i ∈ cxWordPositiveSlots u) :
    cxNativeJoinedBasis V J hJ b c (u i) ∈ cxType (cxExtend V J.toLinearMap) Complex.I := by
  obtain ⟨j,hj⟩ := (cx_word_pos_slot_iff u i).mp hi
  rw [hj, cx_native_joined_basis_pos]
  exact (b j).property

omit [FiniteDimensional ℝ V] in
theorem cx_native_joined_tuple_neg {k : ℕ} {P N : Type*}
    (b : Basis P ℂ (PosTensorTan V J)) (c : Basis N ℂ (NegTensorTan V J))
    (u : Fin k → P ⊕ N) (i : Fin k) (hi : i ∉ cxWordPositiveSlots u) :
    cxNativeJoinedBasis V J hJ b c (u i) ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I) := by
  obtain ⟨j,hj⟩ := (cx_word_neg_slot_iff u i).mp hi
  rw [hj, cx_native_joined_basis_neg]
  exact (c j).property

theorem cx_native_exact_grade_mem_of_basis_vanish {k : ℕ} {P N : Type*} [Fintype P] [Fintype N]
    (b : Basis P ℂ (PosTensorTan V J)) (c : Basis N ℂ (NegTensorTan V J))
    (p : Fin (k+1)) (w : ActualAlt (Fin k) (Cx V))
    (h : ∀ u : Fin k → P ⊕ N, cxWordPositiveDegree u ≠ p →
      w (fun i => cxNativeJoinedBasis V J hJ b c (u i)) = 0) :
    w ∈ cxNativeExactGrade V J p := by
  let B := cxNativeJoinedBasis V J hJ b c
  rw [cx_alt_all_basis_det_expansion B w]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro u _
  by_cases hu : cxWordPositiveDegree u = p
  · apply Submodule.smul_mem
    have hi := cx_native_joined_basis_word_mem V J hJ b c u
    rw [hu] at hi
    exact hi
  · rw [h u hu, zero_smul]
    exact Submodule.zero_mem _

include hJ in
theorem cx_native_exact_grade_iff_kernel_tuple_support {k : ℕ} (p : Fin (k+1))
    (w : ActualAlt (Fin k) (Cx V)) :
    w ∈ cxNativeExactGrade V J p ↔
      ∀ (x : Fin k → Cx V) (s : Finset (Fin k)),
        (∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I) →
        (∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I)) →
        s.card ≠ p.val → w x = 0 := by
  constructor
  · intro hw x s hp hn hs
    exact cx_native_exact_grade_wrong_count V J p x s hp hn hs hw
  · intro hw
    letI := cx_actual_finite_complexification V
    let b := Basis.ofVectorSpace ℂ (PosTensorTan V J)
    let c := Basis.ofVectorSpace ℂ (NegTensorTan V J)
    apply cx_native_exact_grade_mem_of_basis_vanish V J hJ b c p w
    intro u hu
    exact hw _ (cxWordPositiveSlots u)
      (cx_native_joined_tuple_pos V J hJ b c u)
      (cx_native_joined_tuple_neg V J hJ b c u) (fun h => hu (Fin.ext h))

end Detection

section Sum
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →L[ℝ] V) (k : ℕ)

abbrev cxNativeGradeFamily := (p : Fin (k+1)) → cxNativeExactGrade V J p

def cxNativeGradeSum : cxNativeGradeFamily V J k →ₗ[ℂ] ActualAlt (Fin k) (Cx V) where
  toFun a := ∑ p, (a p).val
  map_add' a b := by
    change (∑ p, ((a p).val + (b p).val)) = _
    exact Finset.sum_add_distrib
  map_smul' c a := by
    change (∑ p, c • (a p).val) = c • ∑ p, (a p).val
    rw [Finset.smul_sum]

theorem cx_grade_sum_eval_on_typed_tuple (a : cxNativeGradeFamily V J k) (p : Fin (k+1))
    (x : Fin k → Cx V) (s : Finset (Fin k)) (hs : s.card = p.val)
    (hp : ∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I)) :
    cxNativeGradeSum V J k a x = (a p).val x := by
  change cxAltEvalLinear x (∑ j, (a j).val) = cxAltEvalLinear x (a p).val
  rw [map_sum]
  apply Fintype.sum_eq_single p
  intro q hq
  exact cx_native_exact_grade_wrong_count V J q x s hp hn
    (fun h => hq (Fin.ext (h.symm.trans hs))) (a q).property

theorem cx_grade_mem_sum_range (p : Fin (k+1)) {w : ActualAlt (Fin k) (Cx V)}
    (hw : w ∈ cxNativeExactGrade V J p) : w ∈ (cxNativeGradeSum V J k).range := by
  classical
  let z : cxNativeExactGrade V J p := ⟨w,hw⟩
  let d : cxNativeGradeFamily V J k := Pi.single p z
  refine ⟨d, ?_⟩
  change (∑ j, (d j).val) = w
  rw [Fintype.sum_eq_single p]
  · simp [d,z]
  · intro q hq
    have hd : d q = 0 := by
      unfold d
      rw [Pi.single_eq_of_ne hq]
    rw [hd, Submodule.coe_zero]


variable (hJ : ∀ z, J (J z) = -z)

include hJ in
theorem cx_grade_sum_surjective : Function.Surjective (cxNativeGradeSum V J k) := by
  intro w
  letI := cx_actual_finite_complexification V
  let b := Basis.ofVectorSpace ℂ (PosTensorTan V J)
  let c := Basis.ofVectorSpace ℂ (NegTensorTan V J)
  let B := cxNativeJoinedBasis V J hJ b c
  have hw : w ∈ (cxNativeGradeSum V J k).range := by
    rw [cx_alt_all_basis_det_expansion B w]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem
    exact cx_grade_mem_sum_range V J k (cxWordPositiveDegree u)
      (cx_native_joined_basis_word_mem V J hJ b c u)
  exact hw

include hJ in
theorem cx_grade_sum_injective : Function.Injective (cxNativeGradeSum V J k) := by
  intro a z h
  funext p
  apply Subtype.ext
  letI := cx_actual_finite_complexification V
  let b := Basis.ofVectorSpace ℂ (PosTensorTan V J)
  let c := Basis.ofVectorSpace ℂ (NegTensorTan V J)
  let B := cxNativeJoinedBasis V J hJ b c
  apply cx_alt_eq_of_basis_tuple_eval B
  intro u
  let x := fun i => B (u i)
  let s := cxWordPositiveSlots u
  have hp := cx_native_joined_tuple_pos V J hJ b c u
  have hn := cx_native_joined_tuple_neg V J hJ b c u
  change (a p).val x = (z p).val x
  by_cases hs : s.card = p.val
  · have hh := DFunLike.congr_fun h x
    rw [cx_grade_sum_eval_on_typed_tuple V J k a p x s hs hp hn,
      cx_grade_sum_eval_on_typed_tuple V J k z p x s hs hp hn] at hh
    exact hh
  · rw [cx_native_exact_grade_wrong_count V J p x s hp hn hs (a p).property,
      cx_native_exact_grade_wrong_count V J p x s hp hn hs (z p).property]

include hJ in
def cxNativeGradeDecomposition : ActualAlt (Fin k) (Cx V) ≃ₗ[ℂ] cxNativeGradeFamily V J k :=
  (LinearEquiv.ofBijective (cxNativeGradeSum V J k)
    ⟨cx_grade_sum_injective V J k hJ, cx_grade_sum_surjective V J k hJ⟩).symm

theorem cx_native_grade_decomposition_inverse (a : cxNativeGradeFamily V J k) :
    (cxNativeGradeDecomposition V J k hJ).symm a = ∑ p, (a p).val := rfl

theorem cx_native_grade_decomposition_recovers (w : ActualAlt (Fin k) (Cx V)) :
    (∑ p, (cxNativeGradeDecomposition V J k hJ w p).val) = w :=
  LinearEquiv.symm_apply_apply (cxNativeGradeDecomposition V J k hJ) w

theorem cx_native_projected_grade_matches_true_type_tuple (w : ActualAlt (Fin k) (Cx V))
    (p : Fin (k+1)) (x : Fin k → Cx V) (s : Finset (Fin k)) (hs : s.card = p.val)
    (hp : ∀ i ∈ s, x i ∈ cxType (cxExtend V J.toLinearMap) Complex.I)
    (hn : ∀ i ∉ s, x i ∈ cxType (cxExtend V J.toLinearMap) (-Complex.I)) :
    (cxNativeGradeDecomposition V J k hJ w p).val x = w x := by
  have h := DFunLike.congr_fun (cx_native_grade_decomposition_recovers V J k hJ w) x
  change cxNativeGradeSum V J k (cxNativeGradeDecomposition V J k hJ w) x = w x at h
  rw [cx_grade_sum_eval_on_typed_tuple V J k _ p x s hs hp hn] at h
  exact h

end Sum

#print axioms cx_native_exact_grade_wrong_count
#print axioms cx_native_joined_tuple_pos
#print axioms cx_native_joined_tuple_neg
#print axioms cx_native_exact_grade_mem_of_basis_vanish
#print axioms cx_native_exact_grade_iff_kernel_tuple_support
#print axioms cxNativeGradeSum
#print axioms cx_grade_sum_eval_on_typed_tuple
#print axioms cx_grade_mem_sum_range
#print axioms cx_grade_sum_surjective
#print axioms cx_grade_sum_injective
#print axioms cxNativeGradeDecomposition
#print axioms cx_native_grade_decomposition_inverse
#print axioms cx_native_grade_decomposition_recovers
#print axioms cx_native_projected_grade_matches_true_type_tuple

end CannasHarness.Chapter14ActualComplexification
