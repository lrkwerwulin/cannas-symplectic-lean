import CannasHarness.Chapter11HoferNativeBishopOrderedJetWord

/-! A coefficient derivative and its ordered jet slots record true
signed-source monomials. The bookkeeping keeps the positive
orders, total order and multiplicities through each derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18300000
set_option synthInstance.maxHeartbeats 1090000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel

structure NativeBishopCRForceTerm where
  degree : ℕ
  args : Fin degree→NativeBishopCRWord
  last : NativeBishopCRWord

namespace NativeBishopCRForceTerm

def weight (t : NativeBishopCRForceTerm) : ℕ :=
  (∑ i,(t.args i).length)+t.last.length

def profile (t : NativeBishopCRForceTerm) (d : ℕ) : Prop :=
  0<t.degree ∧ (∀ i,0<(t.args i).length) ∧ 0<t.last.length ∧ t.weight=d

def growCoefficient (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis) :
    NativeBishopCRForceTerm := ⟨t.degree+1,Fin.cons [e] t.args,t.last⟩

def growArg (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis) (i : Fin t.degree) :
    NativeBishopCRForceTerm := ⟨t.degree,Function.update t.args i (e::t.args i),t.last⟩

def growLast (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis) :
    NativeBishopCRForceTerm := ⟨t.degree,t.args,e::t.last⟩

def variationTerms (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis) :
    List NativeBishopCRForceTerm :=
  t.growLast e :: t.growCoefficient e :: List.ofFn (t.growArg e)

def operatorTerm (e : NativeBishopCRAxis) (w : NativeBishopCRWord) :
    NativeBishopCRForceTerm := ⟨1,fun _=>[e],0::w⟩

theorem growCoefficient_profile (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis)
    {d : ℕ} (h : t.profile d) : (t.growCoefficient e).profile (d+1) := by
  refine ⟨by simp [growCoefficient],?_,h.2.2.1,?_⟩
  · intro i
    exact Fin.cases (by simp [growCoefficient]) (fun j=>by simpa [growCoefficient] using h.2.1 j) i
  · have hW := h.2.2.2
    dsimp [weight] at hW
    simp only [weight,growCoefficient,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      List.length_singleton]
    omega

theorem growArg_profile (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis) (i : Fin t.degree)
    {d : ℕ} (h : t.profile d) : (t.growArg e i).profile (d+1) := by
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simp [growArg]
    · simpa [growArg,Function.update_of_ne hj] using h.2.1 j
  · let A := fun j=> (t.args j).length
    let C := fun j=> (Function.update t.args i (e::t.args i) j).length
    have hA := Finset.sum_erase_add (Finset.univ : Finset (Fin t.degree)) A (Finset.mem_univ i)
    have hC := Finset.sum_erase_add (Finset.univ : Finset (Fin t.degree)) C (Finset.mem_univ i)
    have hEq : (∑ j∈(Finset.univ : Finset (Fin t.degree)).erase i,C j)=
        ∑ j∈(Finset.univ : Finset (Fin t.degree)).erase i,A j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [A,C,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hi : C i=A i+1 := by simp [A,C]
    rw [hEq,hi] at hC
    have hW : (∑ j,A j)+t.last.length=d := h.2.2.2
    change (∑ j,C j)+t.last.length=d+1
    omega

theorem growLast_profile (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis)
    {d : ℕ} (h : t.profile d) : (t.growLast e).profile (d+1) := by
  refine ⟨h.1,h.2.1,by simp [growLast],?_⟩
  have hW := h.2.2.2
  dsimp [weight] at hW
  simp only [weight,growLast,List.length_cons]
  omega

theorem variation_terms_profile (t : NativeBishopCRForceTerm) (e : NativeBishopCRAxis)
    {d : ℕ} (h : t.profile d) {q : NativeBishopCRForceTerm} (hq : q∈t.variationTerms e) :
    q.profile (d+1) := by
  rw [variationTerms,List.mem_cons,List.mem_cons,List.mem_ofFn'] at hq
  rcases hq with hq|hq|⟨i,hi⟩
  · subst q
    exact t.growLast_profile e h
  · subst q
    exact t.growCoefficient_profile e h
  · rw [←hi]
    exact t.growArg_profile e i h

theorem operator_term_profile (e : NativeBishopCRAxis) (w : NativeBishopCRWord) :
    (operatorTerm e w).profile (w.length+2) := by
  simp [operatorTerm,profile,weight]
  omega

end NativeBishopCRForceTerm

def nativeBishopCRWordForceTerms : NativeBishopCRWord→List NativeBishopCRForceTerm
  | [] => []
  | e::w => NativeBishopCRForceTerm.operatorTerm e w ::
    (nativeBishopCRWordForceTerms w).flatMap (fun t=>t.variationTerms e)

theorem native_bishop_CR_word_force_term_profile (w : NativeBishopCRWord)
    {t : NativeBishopCRForceTerm} (ht : t∈nativeBishopCRWordForceTerms w) :
    t.profile (w.length+1) := by
  induction w generalizing t with
  | nil => exact False.elim (List.not_mem_nil ht)
  | cons e w h =>
    rw [nativeBishopCRWordForceTerms,List.mem_cons,List.mem_flatMap] at ht
    rcases ht with ht|⟨q,hq,ht⟩
    · subst t
      exact NativeBishopCRForceTerm.operator_term_profile e w
    · exact q.variation_terms_profile e (h hq) ht

#print axioms NativeBishopCRForceTerm.variation_terms_profile
#print axioms native_bishop_CR_word_force_term_profile
end CannasHarness.Smooth.Ch11HoferNativeBubble
