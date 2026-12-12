import CannasHarness.Chapter30ActualPairedTopAlternatization
import CannasHarness.Chapter30ActualPfaffianPairPermutations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Exact canonical paired-basis normalization. Unpaired terms have
a zero factor. Every paired term is +1 after its actual permutation
sign, and the number of them is exactly 2^n n!. The canonical skew
matrix has determinant +1 by its unique nonzero determinant term. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Function Module Matrix
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

def pairSlotWeight (a : Bool) : ℝ := if a then -1 else 1

variable {J : Type*}
local notation "Slots" => (J×Bool)

def canonicalPairedSkew (J : Type*) [DecidableEq J] : Matrix (J×Bool) (J×Bool) ℝ :=
  fun p q => if p=(q.1,!q.2) then pairSlotWeight p.2 else 0

variable [Fintype J] [DecidableEq J]

omit [Fintype J] in
@[simp] theorem canonical_paired_skew_on_pair (i : J) (a : Bool) :
    canonicalPairedSkew J (i,a) (i,!a)=pairSlotWeight a := by
  cases a <;> simp [canonicalPairedSkew]

private theorem canonical_pair_weight_sign (a : Bool) :
    pairSlotWeight a = ((Equiv.Perm.sign (pairSlotFlip a) : ℤ) : ℝ) := by
  cases a
  · simp [pairSlotWeight,pairSlotFlip]
  · rw [show pairSlotFlip true=Equiv.swap false true from rfl,
      Equiv.Perm.sign_swap (by decide : false ≠ true)]
    simp [pairSlotWeight]

private theorem sign_cast_mul_self {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Equiv.Perm.sign σ • ((Equiv.Perm.sign σ : ℤ) : ℝ)=1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,Units.smul_def]

private theorem canonical_signed_term_eq
    {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (v : Slots→V)
    (hForm : ∀ p q : Slots, B (v p) (v q)=canonicalPairedSkew J p q)
    (σ : Equiv.Perm Slots) [Decidable (PairedPermutation σ)] :
    Equiv.Perm.sign σ • (∏ i : J, B (v (σ (i,false))) (v (σ (i,true)))) =
      if PairedPermutation σ then 1 else 0 := by
  by_cases hσ : PairedPermutation σ
  · rw [if_pos hσ]
    obtain ⟨⟨π,b⟩,he⟩ := (pairPermutationEquiv (J:=J)).surjective ⟨σ,hσ⟩
    have hEq : pairPermutation π b=σ := congrArg Subtype.val he
    subst σ
    have hProd : (∏ i : J, B (v (pairPermutation π b (i,false))) (v (pairPermutation π b (i,true)))) =
        ((Equiv.Perm.sign (pairPermutation π b) : ℤ) : ℝ) := by
      simp only [hForm,pair_permutation_apply,pair_slot_flip_false,pair_slot_flip_true,
        canonical_paired_skew_on_pair,canonical_pair_weight_sign,pair_permutation_sign_exact,Units.coe_prod,
        Int.cast_prod]
    rw [hProd]
    exact sign_cast_mul_self (pairPermutation π b)
  · rw [if_neg hσ]
    unfold PairedPermutation at hσ
    push Not at hσ
    obtain ⟨i,hi⟩ := hσ
    have hZ : B (v (σ (i,false))) (v (σ (i,true)))=0 := by
      rw [hForm,canonicalPairedSkew,if_neg]
      intro he
      exact hi (congrArg Prod.fst he).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hZ,smul_zero]

/-- Evaluation on the actual ordered Darboux pairs; its unnormalized
wedge is n!, not 1 or (2n)!. -/
theorem actual_normalized_top_wedge_canonical_evaluation
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (v : Slots→V)
    (hForm : ∀ p q : Slots, B (v p) (v q)=canonicalPairedSkew J p q) :
    actualNormalizedPairedTopWedge B v=1 := by
  classical
  rw [actual_normalized_paired_top_wedge_sum]
  simp only [canonical_signed_term_eq B v hForm]
  rw [←Finset.sum_filter]
  have hCard : ((Finset.univ.filter (PairedPermutation (J:=J))).card : ℝ) =
      (Nat.factorial (Fintype.card J) : ℝ) * (2:ℝ)^(Fintype.card J) := by
    rw [←Fintype.card_subtype, pair_permutation_card_exact,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hCard,mul_comm (Nat.factorial (Fintype.card J) : ℝ)]
  exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (by positivity))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

/-- True determinant of the standard paired skew matrix. -/
theorem actual_canonical_paired_skew_det_one :
    Matrix.det (canonicalPairedSkew J)=1 := by
  classical
  let δ : Equiv.Perm Slots := pairPermutation 1 (fun _ => true)
  have hD (p : Slots) : δ p=(p.1,!p.2) := by
    obtain ⟨i,a⟩ := p
    cases a <;> simp [δ]
  rw [Matrix.det_apply,Finset.sum_eq_single δ]
  · have hS : Equiv.Perm.sign δ = ∏ _ : J, Equiv.Perm.sign (pairSlotFlip true) :=
      pair_permutation_sign_exact _ _
    have hCanonical : (∏ p : Slots, canonicalPairedSkew J (δ p) p) =
        ((Equiv.Perm.sign δ : ℤ) : ℝ) := by
      rw [Fintype.prod_prod_type,hS,Units.coe_prod,Int.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fintype.prod_bool,←canonical_pair_weight_sign]
      simp [hD,canonicalPairedSkew,pairSlotWeight]
    rw [hCanonical]
    exact sign_cast_mul_self δ
  · intro σ _ hσ
    obtain ⟨p,hp⟩ : ∃ p : Slots, σ p≠δ p := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hZ : canonicalPairedSkew J (σ p) p=0 := by
      simp [canonicalPairedSkew,←hD p,hp]
    rw [Finset.prod_eq_zero (f:=fun a : Slots => canonicalPairedSkew J (σ a) a) (Finset.mem_univ p) hZ,smul_zero]
  · intro h
    exact (h (Finset.mem_univ δ)).elim

#print axioms canonical_paired_skew_on_pair
#print axioms actual_normalized_top_wedge_canonical_evaluation
#print axioms actual_canonical_paired_skew_det_one
end CannasHarness.Smooth.Ch30ActualTopWedge
