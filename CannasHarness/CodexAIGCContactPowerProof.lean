import CannasHarness.CodexAIGCContactLiteralCriterion
import CannasHarness.Receipt_7ff2f9ce43d21e26
import CannasHarness.CodexAIGCContactPairIndices
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A defining form of a contact field has a symplectically paired
tuple in the order e₀,f₀,e₁,f₁,… in its actual hyperplane. -/
theorem ch10_exists_adjacent_contact_tuple (H : ContactStructure E M) (n : ℕ)
    (hd : Module.finrank ℝ E = 2 * n + 1) (U : Set M) (hU : IsOpen U)
    (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) :
    ∃ v : Fin (2 * n) → E, (∀ i, v i ∈ H.hyperplanes p) ∧
      ∀ i j, (show E [⋀^Fin 2]→L[ℝ] ℝ from Form.exteriorDerivative α p) ![v i,v j] =
        if i.val / 2 = j.val / 2 then
          if i.val % 2 = j.val % 2 then 0 else if i.val % 2 = 0 then 1 else -1
        else 0 := by
  classical
  let K : Submodule ℝ E := H.hyperplanes p
  let A := ch10ContactCovector α p
  let B : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
  let C := ch10ContactExteriorPairing α p
  have hC (u v : E) : C u v = B ![u,v] := ch10ContactExteriorPairing_apply α p u v
  have hs (u v : E) : C u v = -C v u := by
    rw [hC, hC]
    have h : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
      funext i
      fin_cases i <;> rfl
    have hs' := B.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
    change B (![u,v] ∘ Equiv.swap 0 1) = -B ![u,v] at hs'
    rw [h] at hs'
    linarith
  let T : LinearMap.BilinForm ℝ K := {
    toFun := fun u => (C u).comp K.subtype
    map_add' := by intro u v; ext z; simp
    map_smul' := by intro c u; ext z; simp }
  have hT (u v : K) : T u v = C u v := rfl
  obtain ⟨k,m,b,hrad,hee,hff,hef⟩ := CannasHarness.standard_form T (fun u v => hs u v)
  have hk : k = 0 := by
    by_contra hh
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hh⟩
    have hz : b (.inl i) = 0 := by
      apply Subtype.ext
      apply H.contact U α hU hα p hp _ (b (.inl i)).property
      intro w hw
      exact (hC _ _).symm.trans (hrad i ⟨w,hw⟩)
    exact b.ne_zero _ hz
  have hdim := Submodule.finrank_add_eq_of_isCompl
    (ch10_contact_localSplitting H U hU α hα p hp).1
  rw [← ch10_contact_hyperplane_eq_ker H U α hα p hp,
    (ch10_contact_localSplitting H U hU α hα p hp).2.1] at hdim
  have hb := Module.finrank_eq_card_basis b
  simp only [Fintype.card_sum, Fintype.card_fin] at hb
  have hm : m = n := by
    change Module.finrank ℝ K + 1 = Module.finrank ℝ E at hdim
    omega
  subst m
  let half (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by have := i.isLt; omega⟩
  let w (i : Fin (2*n)) : K :=
    if i.val % 2 = 0 then b (.inr (.inl (half i))) else b (.inr (.inr (half i)))
  refine ⟨fun i => w i, fun i => (w i).property, ?_⟩
  intro i j
  change B ![(w i : E),(w j : E)] = _
  rw [← hC, ← hT]
  have hhalf (i j : Fin (2*n)) : half i = half j ↔ i.val / 2 = j.val / 2 :=
    Fin.ext_iff
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · simp [w,hi,hj,hee]
  · simp [w,hi,hj,Ne.symm hj,hef,hhalf]
  · simp only [w, hi, hj, if_false, if_true]
    rw [show T (b (.inr (.inr (half i)))) (b (.inr (.inl (half j)))) =
      -T (b (.inr (.inl (half j)))) (b (.inr (.inr (half i)))) from hs _ _]
    rw [hef]
    simp only [hhalf j i]
    by_cases h : i.val / 2 = j.val / 2
    · simp [h]
    · simp [h, Ne.symm h]
  · have hij : i.val % 2 = j.val % 2 := by omega
    simp [w,hj,hij,hff]

#print axioms ch10_exists_adjacent_contact_tuple
end CannasHarness.Smooth

namespace CannasHarness.Smooth

open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tuple with the pairings of the standard symplectic basis, in adjacent
even-odd order. No linear independence needs to be assumed. -/
def ch10HasAdjacentPairings {n : ℕ} (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * n) → E) : Prop :=
  ∀ i j, B ![v i,v j] =
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = j.val % 2 then 0 else if i.val % 2 = 0 then 1 else -1
    else 0

private theorem ch10Pair_delete_preserves_pairings {n : ℕ}
    (B : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin (2 * (n + 1)) → E)
    (h : ch10HasAdjacentPairings B v) (i : Fin (2 * n + 1)) (hi : i.val % 2 = 0) :
    ch10HasAdjacentPairings B (i.removeNth (i.castSucc.removeNth v)) := by
  intro a b
  let F (u : Fin (2 * n)) := i.castSucc.succAbove (i.succAbove u)
  change B ![v (F a),v (F b)] = _
  rw [h]
  have hf (u : Fin (2 * n)) :
      (F u).val = if u.val < i.val then u.val else u.val + 2 :=
    ch10Pair_delete_val i u
  have hm (u : Fin (2 * n)) : (F u).val % 2 = u.val % 2 := by
    rw [hf]
    split <;> omega
  have he : (F a).val / 2 = (F b).val / 2 ↔ a.val / 2 = b.val / 2 := by
    rw [hf a, hf b]
    split <;> split <;> omega
  simp only [hm, he]

/-- On an adjacent symplectic tuple, the unscaled n-th wedge power
evaluates to n!, with the textbook wedge normalization. -/
theorem ch10TwoFormPower_eval_adjacent (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (n : ℕ) (v : Fin (2 * n) → E) (hv : ch10HasAdjacentPairings B v) :
    ch10TwoFormPower B n v = (n.factorial : ℝ) := by
  induction n with
  | zero => change (1 : ℝ) = (Nat.factorial 0 : ℝ); norm_num
  | succ n ih =>
    change ch10WedgeTwo B (ch10TwoFormPower B n) v = _
    rw [ch10WedgeTwo_eval]
    let g (i j : Fin (2 * n + 1)) : ℝ :=
      (-1 : ℤ) ^ (i + j : ℕ) •
        ((B ![v i.castSucc,v j.succ] - B ![v j.succ,v i.castSucc]) *
          ch10TwoFormPower B n (j.removeNth (i.castSucc.removeNth v)))
    have hg (i j : Fin (2 * n + 1)) (_ : i ≤ j)
        (h : i.val / 2 ≠ j.succ.val / 2) : g i j = 0 := by
      dsimp [g]
      rw [hv, hv]
      have h₁ : i.castSucc.val / 2 ≠ j.succ.val / 2 := h
      rw [if_neg h₁, if_neg (Ne.symm h₁), sub_self, zero_mul, smul_zero]
    change (1 / 2 : ℝ) * (∑ i, ∑ j ∈ Finset.Ici i, g i j) = _
    rw [ch10Pair_sum_collapse g hg]
    have hs (k : Fin (n + 1)) : g (ch10PairPivot k) (ch10PairPivot k) =
        2 * (n.factorial : ℝ) := by
      let i : Fin (2 * n + 1) := ch10PairPivot k
      have h₀ : i.val % 2 = 0 := by change (2 * k.val) % 2 = 0; omega
      have h₁ : i.castSucc.val / 2 = i.succ.val / 2 := by
        change (2 * k.val) / 2 = (2 * k.val + 1) / 2
        omega
      have h₂ : i.castSucc.val % 2 = 0 := h₀
      have h₃ : i.succ.val % 2 = 1 := by change (2 * k.val + 1) % 2 = 1; omega
      change g i i = _
      dsimp only [g]
      rw [hv, hv, ih _ (ch10Pair_delete_preserves_pairings B v hv i h₀), ch10Pair_sign_diag]
      simp only [if_pos h₁, if_pos h₁.symm, h₂, h₃]
      norm_num
    simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The forward implication for the actual alternating form, with
no restriction on the odd dimension beyond dim E = 2n+1. -/
theorem ch10_contact_topForm
    (H : ContactStructure E M) (n : ℕ) (hd : Module.finrank ℝ E = 2 * n + 1)
    (U : Set M) (hU : IsOpen U) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α U) (p : M) (hp : p ∈ U) :
    ch10ContactTopForm α n p ≠ 0 := by
  obtain ⟨v, hv, hpair⟩ := ch10_exists_adjacent_contact_tuple H n hd U hU α hα p hp
  refine ch10ContactTopForm_ne_zero_of_restriction H U hU α hα p hp n v hv ?_
  rw [ch10TwoFormPower_eval_adjacent _ n v hpair]
  exact_mod_cast (Nat.factorial_ne_zero n)

/-- Cannas da Silva, Proposition 10.3, proved for the literal wedge
in every finite-dimensional real model of dimension 2n+1. -/
theorem ch10_literalContactCriterion (H : HyperplaneField E M) (n : ℕ) :
    ch10LiteralContactCriterionStatement H n := by
  intro hd hcodim hlocal
  refine ⟨?_, ch10_contactStructure_of_literalTopForm H n hd hcodim hlocal⟩
  rintro ⟨C, rfl⟩ U α hU hα p hp
  exact ch10_contact_topForm C n hd U hU α hα p hp

#print axioms ch10HasAdjacentPairings
#print axioms ch10TwoFormPower_eval_adjacent
#print axioms ch10_contact_topForm
#print axioms ch10_literalContactCriterion

end CannasHarness.Smooth
