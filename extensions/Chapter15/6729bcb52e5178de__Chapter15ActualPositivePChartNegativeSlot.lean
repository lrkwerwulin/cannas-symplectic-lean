import CannasHarness.Chapter14ActualChartExteriorTypeSupport
import CannasHarness.Chapter14ActualNativeOneFormNegativeReadout

/-! For every finite p, evaluating the actual (p,1) component
on p positive slots and one negative slot isolates the derivative in
the negative slot. The wrong omitted tails vanish by the literal
cardinality ledger. No rank or positive-degree assumption is needed. -/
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
variable {κ : Type*} [Fintype κ] {p : ℕ}

theorem cx_actual_local_positive_p_signed_isolates_negative
    (B : Basis κ ℂ (Cx E)) (W : E → ActualAlt (Fin p) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (hW : ∀ᶠ y in 𝓝 x, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (Fin.last p))
    (v : Fin (p+1) → Cx E) (s : Finset (Fin (p+1))) (i : Fin (p+1))
    (hs : s.card = p) (hc : sᶜ = {i})
    (hp : ∀ j ∈ s, v j ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) Complex.I)
    (hn : ∀ j ∉ s, v j ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I)) :
    let T := cxActualComplexAltSlotD B W x
    cxActualLocalSignedExterior B W x v =
      (-1 : ℂ)^i.val * T (v i) (fun j => v (i.succAbove j)) := by
  intro T
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  have htail (u : Cx E) : T u ∈ cxNativeExactGrade E J (Fin.last p) :=
    cx_actual_derivative_complex_tail_grade E J (cx_atlas_model_J_square E) B (Fin.last p) W x hd hW u
  rw [cx_actual_local_signed_exterior_eval]
  change (∑ j : Fin (p+1), (-1 : ℂ)^j.val * T (v j) (fun l => v (j.succAbove l))) = _
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hji
    have hj : j ∈ s := by
      by_contra h
      have h' : j ∈ sᶜ := Finset.mem_compl.mpr h
      rw [hc] at h'
      exact hji (Finset.mem_singleton.mp h')
    let t := cxOmittedPositiveSlots s j
    have hpos (l : Fin p) (hl : l ∈ t) : v (j.succAbove l) ∈ cxType A Complex.I :=
      hp _ (Finset.mem_filter.mp hl).2
    have hneg (l : Fin p) (hl : l ∉ t) : v (j.succAbove l) ∈ cxType A (-Complex.I) :=
      hn _ (fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have htailcount : t.card ≠ (Fin.last p).val := by
      have hsPos : 0 < s.card := Finset.card_pos.mpr ⟨j,hj⟩
      rw [cx_omitted_positive_slots_card, if_pos hj, hs]
      change p - 1 ≠ p
      omega
    have hz := cx_native_exact_grade_wrong_count E J (Fin.last p)
      (fun l => v (j.succAbove l)) t hpos hneg htailcount (htail (v j))
    rw [hz, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem cx_actual_local_positive_p_bar_zero_iff_negative_slot (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin p) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (hW : ∀ᶠ y in 𝓝 x, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (Fin.last p)) :
    let T := cxActualComplexAltSlotD B W x
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) (Fin.last p).castSucc
      (cxActualLocalSignedExterior B W x) = 0 ↔
      ∀ q : Cx E, q ∈ cxType (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I) → T q = 0 := by
  intro T
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  let D := cxActualLocalSignedExterior B W x
  let P := cxNativeTypeProjection E J (cx_atlas_model_J_square E) (Fin.last p).castSucc
  have htail (u : Cx E) : T u ∈ cxNativeExactGrade E J (Fin.last p) :=
    cx_actual_derivative_complex_tail_grade E J (cx_atlas_model_J_square E) B (Fin.last p) W x hd hW u
  change P D = 0 ↔ _
  constructor
  · intro h q hq
    have hfix := (cx_actual_type_projection_eq_self_iff E J
      (cx_atlas_model_J_square E) (Fin.last p) (T q)).mpr (htail q)
    have hProj : cxNativeTypeProjection E J (cx_atlas_model_J_square E) (Fin.last p) (T q) = 0 := by
      apply cx_actual_type_projection_zero_from_matching_tuples E J (cx_atlas_model_J_square E)
      intro u s hpos _ hs
      have hs' : s = Finset.univ := s.card_eq_iff_eq_univ.mp (by simpa only [Fin.val_last, Fintype.card_fin] using hs)
      have hpos' (j : Fin p) : u j ∈ cxType A Complex.I := hpos j (by rw [hs']; simp)
      let v : Fin (p+1) → Cx E := Fin.cons q u
      let S : Finset (Fin (p+1)) := Finset.univ.erase 0
      have hS : S.card = p := by
        change (Finset.univ.erase (0 : Fin (p+1))).card = p
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
        omega
      have hC : Sᶜ = {(0 : Fin (p+1))} := by
        ext j
        rw [Finset.mem_compl, Finset.mem_singleton]
        simp [S]
      have hP (j : Fin (p+1)) (hj : j ∈ S) : v j ∈ cxType A Complex.I := by
        cases j using Fin.cases with
        | zero =>
          have hh : (0 : Fin (p+1)) ∉ S := by simp [S]
          exact (hh hj).elim
        | succ j => simpa only [v, Fin.cons_succ] using hpos' j
      have hN (j : Fin (p+1)) (hj : j ∉ S) : v j ∈ cxType A (-Complex.I) := by
        have hj' : j = 0 := by
          by_contra hh
          exact hj (by simp [S, hh])
        subst j
        exact hq
      have hMatch := cx_native_projected_grade_matches_true_type_tuple E J (p+1)
        (cx_atlas_model_J_square E) D (Fin.last p).castSucc v S hS hP hN
      change P D v = D v at hMatch
      rw [h, AlternatingMap.zero_apply] at hMatch
      have hD := cx_actual_local_positive_p_signed_isolates_negative E B W x hd hW v S 0 hS hC hP hN
      have hRest : (fun j : Fin p => v ((0 : Fin (p+1)).succAbove j)) = u := by
        funext j
        simp only [v,Fin.zero_succAbove,Fin.cons_succ]
      have hZero : v 0 = q := rfl
      change D v = (-1 : ℂ)^(0 : Fin (p+1)).val * T (v 0)
        (fun j : Fin p => v ((0 : Fin (p+1)).succAbove j)) at hD
      rw [hZero, hRest] at hD
      simpa only [show (0 : Fin (p+1)).val = 0 by rfl, pow_zero, one_mul] using (hMatch.trans hD).symm
    exact hfix.symm.trans hProj
  · intro h
    apply cx_actual_type_projection_zero_from_matching_tuples E J (cx_atlas_model_J_square E)
    intro v s hp hn hs
    have hs' : s.card = p := hs
    have hc : (sᶜ).card = 1 := by
      rw [Finset.card_compl,Fintype.card_fin,hs']
      omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
    have hni : i ∉ s := Finset.mem_compl.mp (by rw [hi]; simp)
    have hD := cx_actual_local_positive_p_signed_isolates_negative E B W x hd hW v s i hs' hi hp hn
    change D v = (-1 : ℂ)^i.val * T (v i) (fun j => v (i.succAbove j)) at hD
    exact hD.trans (by rw [h (v i) (hn i hni), AlternatingMap.zero_apply, mul_zero])

end Model

#print axioms cx_actual_local_positive_p_signed_isolates_negative
#print axioms cx_actual_local_positive_p_bar_zero_iff_negative_slot

end CannasHarness.Chapter14ActualComplexification
