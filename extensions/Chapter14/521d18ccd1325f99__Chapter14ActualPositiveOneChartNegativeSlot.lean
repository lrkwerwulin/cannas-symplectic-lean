import CannasHarness.Chapter14ActualSignedExteriorTwoTypes
import CannasHarness.Chapter14ActualNativeOneFormNegativeReadout

/-!
# The mixed exterior of a true positive one-form detects its negative derivative slot

On a genuine model, differentiation preserves the positive tail. On
a negative/positive two-tuple the other term in the original signed
sum vanishes. Testing both eigenparts therefore detects the literal
negative derivative slot, without changing the alternating carrier.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1330000
noncomputable section

open Filter Module
open scoped ContDiff Manifold TensorProduct BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section Local
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ]

private theorem cx_actual_positive_one_vanish_negative_tail
    (q : ActualAlt (Fin 1) (Cx E)) (hq : q ∈ cxNativeExactGrade E (cxAtlasModelJ E) (1 : Fin 2))
    (u : Cx E) (hu : u ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I)) :
    q (fun _ => u) = 0 :=
  cx_native_exact_grade_wrong_count E (cxAtlasModelJ E) (1 : Fin 2)
    (fun _ => u) ∅ (by simp) (fun _ _ => hu) (by simp) hq

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
theorem cx_actual_local_signed_exterior_one_two_slots (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin 1) (Cx E)) (x : E) (v : Fin 2 → Cx E) :
    let T := cxActualComplexAltSlotD B W x
    cxActualLocalSignedExterior B W x v = T (v 0) (fun _ => v 1) - T (v 1) (fun _ => v 0) := by
  intro T
  rw [cx_actual_local_signed_exterior_eval, Fin.sum_univ_two]
  have h0 (j : Fin 1) : (0 : Fin 2).succAbove j = 1 := by
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have h1 (j : Fin 1) : (1 : Fin 2).succAbove j = 0 := by
    have h : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  simp only [h0,h1,show (0 : Fin 2).val = 0 by rfl,show (1 : Fin 2).val = 1 by rfl,
    pow_zero,pow_one,one_mul,neg_one_mul, sub_eq_add_neg]
  rfl

theorem cx_actual_local_positive_one_bar_zero_iff_negative_slot (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin 1) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (hW : ∀ᶠ y in 𝓝 x, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (1 : Fin 2)) :
    let T := cxActualComplexAltSlotD B W x
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) (1 : Fin 3)
      (cxActualLocalSignedExterior B W x) = 0 ↔
      ∀ q : Cx E, q ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I) → T q = 0 := by
  intro T
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  let D := cxActualLocalSignedExterior B W x
  let P := cxNativeTypeProjection E J (cx_atlas_model_J_square E) (1 : Fin 3)
  have hA := cx_extend_square E J.toLinearMap (cx_atlas_model_J_square E)
  have htail (u : Cx E) : T u ∈ cxNativeExactGrade E J (1 : Fin 2) :=
    cx_actual_derivative_complex_tail_grade E J (cx_atlas_model_J_square E) B (1 : Fin 2) W x hd hW u
  change P D = 0 ↔ _
  constructor
  · intro h q hq
    apply cx_alt_eq_of_basis_tuple_eval B
    intro v
    let s := B (v 0)
    let sP := cxProject A Complex.I s
    let sN := cxProject A (-Complex.I) s
    have hs : (fun i : Fin 1 => B (v i)) = fun _ : Fin 1 => s := by
      funext i
      rw [Subsingleton.elim (α := Fin 1) i (0 : Fin 1)]
    change T q (fun i : Fin 1 => B (v i)) = 0
    rw [hs]
    change cxActualNativeOneValue E (T q) s = 0
    have hsp : sP ∈ cxType A Complex.I := (cx_type_mem_iff A Complex.I sP).mpr
      (cx_project_eigen A hA Complex.I Complex.I_mul_I s)
    have hsn : sN ∈ cxType A (-Complex.I) := (cx_type_mem_iff A (-Complex.I) sN).mpr
      (cx_project_eigen A hA (-Complex.I) cx_neg_I_mul_neg_I s)
    have hsn0 : cxActualNativeOneValue E (T q) sN = 0 :=
      cx_actual_positive_one_vanish_negative_tail E (T q) (htail q) sN hsn
    rw [← cx_project_sum A Complex.I s, map_add, hsn0, add_zero]
    let z : Fin 2 → Cx E := ![q,sP]
    have hp (i : Fin 2) (hi : i ∈ ({1} : Finset (Fin 2))) : z i ∈ cxType A Complex.I := by
      have hi' : i = 1 := Finset.mem_singleton.mp hi
      subst i
      exact hsp
    have hn (i : Fin 2) (hi : i ∉ ({1} : Finset (Fin 2))) :
        z i ∈ cxType A (-Complex.I) := by
      fin_cases i
      · exact hq
      · exact (hi (Finset.mem_singleton_self _)).elim
    have he := cx_native_projected_grade_matches_true_type_tuple E J 2
      (cx_atlas_model_J_square E) D (1 : Fin 3) z ({1} : Finset (Fin 2)) (by simp) hp hn
    change P D z = D z at he
    rw [h, AlternatingMap.zero_apply] at he
    have H := cx_actual_local_signed_exterior_one_two_slots E B W x z
    change D z = T q (fun _ => sP) - T sP (fun _ => q) at H
    rw [cx_actual_positive_one_vanish_negative_tail E (T sP) (htail sP) q hq, sub_zero] at H
    exact (he.trans H).symm
  · intro h
    apply cx_actual_type_projection_zero_from_matching_tuples E J (cx_atlas_model_J_square E)
    intro v s hp hn hs
    have hs' : s.card = 1 := hs
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs'
    rw [cx_actual_local_signed_exterior_one_two_slots E B W x v]
    change T (v 0) (fun _ => v 1) - T (v 1) (fun _ => v 0) = 0
    fin_cases i
    · have hv : v 1 ∈ cxType A (-Complex.I) := hn 1 (by simp)
      simp only [cx_actual_positive_one_vanish_negative_tail E (T (v 0)) (htail (v 0)) (v 1) hv,
        h (v 1) hv, AlternatingMap.zero_apply, sub_self]
    · have hv : v 0 ∈ cxType A (-Complex.I) := hn 0 (by simp)
      simp only [cx_actual_positive_one_vanish_negative_tail E (T (v 1)) (htail (v 1)) (v 0) hv,
        h (v 0) hv, AlternatingMap.zero_apply, sub_self]

end Local

#print axioms cx_actual_local_signed_exterior_one_two_slots
#print axioms cx_actual_local_positive_one_bar_zero_iff_negative_slot

end CannasHarness.Chapter14ActualComplexification
