import CannasHarness.Chapter14ActualSignedExteriorTwoTypes
import CannasHarness.Chapter14ActualNativeOneFormNegativeReadout

/-! For a truly positive two-form, the signed evaluation of the
(2,1) projection isolates the negative derivative slot on two actual
positive tail arguments. The wrong tails vanish by their exact counts,
and the genuine projection detects the whole coefficient field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1590000
noncomputable section

open Filter Module
open scoped ContDiff Manifold TensorProduct BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_local_positive_two_signed_isolates_negative
    (B : Basis κ ℂ (Cx E)) (W : E → ActualAlt (Fin 2) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (hW : ∀ᶠ y in 𝓝 x, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (2 : Fin 3))
    (v : Fin 3 → Cx E) (s : Finset (Fin 3)) (i : Fin 3)
    (hs : s.card = 2) (hc : sᶜ = {i})
    (hp : ∀ j ∈ s, v j ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) Complex.I)
    (hn : ∀ j ∉ s, v j ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I)) :
    let T := cxActualComplexAltSlotD B W x
    cxActualLocalSignedExterior B W x v =
      (-1 : ℂ)^i.val * T (v i) (fun j => v (i.succAbove j)) := by
  intro T
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  have htail (u : Cx E) : T u ∈ cxNativeExactGrade E J (2 : Fin 3) :=
    cx_actual_derivative_complex_tail_grade E J (cx_atlas_model_J_square E) B (2 : Fin 3) W x hd hW u
  rw [cx_actual_local_signed_exterior_eval]
  change (∑ j : Fin 3, (-1 : ℂ)^j.val * T (v j) (fun l => v (j.succAbove l))) = _
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hji
    have hj : j ∈ s := by
      by_contra h
      have h' : j ∈ sᶜ := Finset.mem_compl.mpr h
      rw [hc] at h'
      exact hji (Finset.mem_singleton.mp h')
    let t := cxOmittedPositiveSlots s j
    have hpos (l : Fin 2) (hl : l ∈ t) : v (j.succAbove l) ∈ cxType A Complex.I :=
      hp _ (Finset.mem_filter.mp hl).2
    have hneg (l : Fin 2) (hl : l ∉ t) : v (j.succAbove l) ∈ cxType A (-Complex.I) :=
      hn _ (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have htailcount : t.card ≠ (2 : Fin 3).val := by
      rw [cx_omitted_positive_slots_card, if_pos hj, hs]
      decide
    have hz := cx_native_exact_grade_wrong_count E J (2 : Fin 3)
      (fun l => v (j.succAbove l)) t hpos hneg htailcount (htail (v j))
    rw [hz, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem cx_actual_local_positive_two_bar_zero_iff_negative_slot (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin 2) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (hW : ∀ᶠ y in 𝓝 x, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (2 : Fin 3)) :
    let T := cxActualComplexAltSlotD B W x
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) (2 : Fin 4)
      (cxActualLocalSignedExterior B W x) = 0 ↔
      ∀ q : Cx E, q ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I) → T q = 0 := by
  intro T
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  let D := cxActualLocalSignedExterior B W x
  let P := cxNativeTypeProjection E J (cx_atlas_model_J_square E) (2 : Fin 4)
  have htail (u : Cx E) : T u ∈ cxNativeExactGrade E J (2 : Fin 3) :=
    cx_actual_derivative_complex_tail_grade E J (cx_atlas_model_J_square E) B (2 : Fin 3) W x hd hW u
  change P D = 0 ↔ _
  constructor
  · intro h q hq
    have hfix := (cx_actual_type_projection_eq_self_iff E J
      (cx_atlas_model_J_square E) (2 : Fin 3) (T q)).mpr (htail q)
    have hProj : cxNativeTypeProjection E J (cx_atlas_model_J_square E) (2 : Fin 3) (T q) = 0 := by
      apply cx_actual_type_projection_zero_from_matching_tuples E J (cx_atlas_model_J_square E)
      intro u s hpos _ hs
      have hs' : s = Finset.univ := s.card_eq_iff_eq_univ.mp (by simpa using hs)
      have hpos' (j : Fin 2) : u j ∈ cxType A Complex.I := hpos j (by rw [hs']; simp)
      let v : Fin 3 → Cx E := Fin.cons q u
      let S : Finset (Fin 3) := Finset.univ.erase 0
      have hS : S.card = 2 := by
        change (Finset.univ.erase (0 : Fin 3)).card = 2
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        decide
      have hC : Sᶜ = {(0 : Fin 3)} := by
        ext j
        rw [Finset.mem_compl, Finset.mem_singleton]
        simp [S]
      have hP (j : Fin 3) (hj : j ∈ S) : v j ∈ cxType A Complex.I := by
        cases j using Fin.cases with
        | zero =>
          have hh : (0 : Fin 3) ∉ S := by simp [S]
          exact (hh hj).elim
        | succ j => simpa only [v, Fin.cons_succ] using hpos' j
      have hN (j : Fin 3) (hj : j ∉ S) : v j ∈ cxType A (-Complex.I) := by
        have hj' : j = 0 := by
          by_contra hh
          exact hj (by simp [S, hh])
        subst j
        exact hq
      have hMatch := cx_native_projected_grade_matches_true_type_tuple E J 3
        (cx_atlas_model_J_square E) D (2 : Fin 4) v S hS hP hN
      change P D v = D v at hMatch
      rw [h, AlternatingMap.zero_apply] at hMatch
      have hD := cx_actual_local_positive_two_signed_isolates_negative E B W x hd hW v S 0 hS hC hP hN
      have hRest : (fun j : Fin 2 => v ((0 : Fin 3).succAbove j)) = u := by
        funext j
        fin_cases j <;> rfl
      have hZero : v 0 = q := rfl
      change D v = (-1 : ℂ)^(0 : Fin 3).val * T (v 0)
        (fun j : Fin 2 => v ((0 : Fin 3).succAbove j)) at hD
      rw [hZero, hRest] at hD
      simpa only [show (0 : Fin 3).val = 0 by rfl, pow_zero, one_mul] using (hMatch.trans hD).symm
    exact hfix.symm.trans hProj
  · intro h
    apply cx_actual_type_projection_zero_from_matching_tuples E J (cx_atlas_model_J_square E)
    intro v s hp hn hs
    have hs' : s.card = 2 := hs
    have hc : (sᶜ).card = 1 := by
      rw [Finset.card_compl, hs']
      decide
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have hni : i ∉ s := Finset.mem_compl.mp (by rw [hi]; simp)
    have hD := cx_actual_local_positive_two_signed_isolates_negative E B W x hd hW v s i hs' hi hp hn
    change D v = (-1 : ℂ)^i.val * T (v i) (fun j => v (i.succAbove j)) at hD
    exact hD.trans (by rw [h (v i) (hn i hni), AlternatingMap.zero_apply, mul_zero])

end Model

#print axioms cx_actual_local_positive_two_signed_isolates_negative
#print axioms cx_actual_local_positive_two_bar_zero_iff_negative_slot

end CannasHarness.Chapter14ActualComplexification
