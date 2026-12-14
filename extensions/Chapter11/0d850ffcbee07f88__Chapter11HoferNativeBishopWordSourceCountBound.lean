import CannasHarness.Chapter11HoferNativeBishopWordForceOrderSeparation

/-! Uniform finite source size and coefficient order at a fixed
derivative length. Repeated ordered terms still retain their
multiplicities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18300000
set_option synthInstance.maxHeartbeats 1070000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

theorem NativeBishopCRForceTerm.degree_succ_le_of_profile
    (t : NativeBishopCRForceTerm) (N : ℕ) (ht : t.profile N) : t.degree+1≤N := by
  have hPos (i : Fin (t.degree+1)) : 1≤(t.allWords i).length :=
    Fin.cases (by simpa [NativeBishopCRForceTerm.allWords] using Nat.succ_le_of_lt ht.2.2.1)
      (fun k=>by simpa [NativeBishopCRForceTerm.allWords] using Nat.succ_le_of_lt (ht.2.1 k)) i
  have h : (∑ _ : Fin (t.degree+1),(1:ℕ))≤∑ i,(t.allWords i).length :=
    Finset.sum_le_sum (fun i _=>hPos i)
  rw [t.sum_all_orders_eq_weight,ht.2.2.2] at h
  simpa using h

def nativeBishopCRSourceCount : ℕ→ℕ
  | 0 => 0
  | m+1 => 1+(m+2)*nativeBishopCRSourceCount m

theorem native_bishop_CR_flatMap_length_bound
    {T T' : Type*} (l : List T) (s : T→List T') (C : ℕ)
    (h : ∀ t∈l,(s t).length≤C) : (l.flatMap s).length≤C*l.length := by
  induction l with
  | nil => simp
  | cons t l hl =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,mul_one]
    exact (Nat.add_le_add (h t List.mem_cons_self)
      (hl (fun t ht=>h t (List.mem_cons_of_mem _ ht)))).trans_eq (Nat.add_comm _ _)

theorem native_bishop_CR_force_terms_length_bound
    (w : NativeBishopCRWord) : (nativeBishopCRWordForceTerms w).length≤nativeBishopCRSourceCount w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w hw =>
    let m := w.length
    let l := nativeBishopCRWordForceTerms w
    have hL (t : NativeBishopCRForceTerm) (ht : t∈l) : (t.variationTerms e).length≤m+2 := by
      have hd := t.degree_succ_le_of_profile _ (native_bishop_CR_word_force_term_profile w ht)
      simp [NativeBishopCRForceTerm.variationTerms]
      omega
    have h := (native_bishop_CR_flatMap_length_bound l (fun t=>t.variationTerms e) (m+2) hL).trans
      (Nat.mul_le_mul_left _ hw)
    change (l.flatMap (fun t=>t.variationTerms e)).length+1≤1+(m+2)*nativeBishopCRSourceCount m
    have h' : (l.flatMap (fun t=>t.variationTerms e)).length+1≤(m+2)*nativeBishopCRSourceCount m+1 :=
      Nat.succ_le_succ h
    exact h'.trans_eq (Nat.add_comm _ _)

#print axioms NativeBishopCRForceTerm.degree_succ_le_of_profile
#print axioms native_bishop_CR_force_terms_length_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
