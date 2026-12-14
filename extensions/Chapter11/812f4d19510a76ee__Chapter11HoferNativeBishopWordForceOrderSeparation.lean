import CannasHarness.Chapter11HoferNativeBishopWordForceBookkeeping

/-! From the exact positive total derivative order, a signed source
at order m≥4 has at most one slot of order above m−2. The formula
does not replace that exceptional high jet by a pointwise cap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1060000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary

def NativeBishopCRForceTerm.allWords (t : NativeBishopCRForceTerm) :
    Fin (t.degree+1)→NativeBishopCRWord :=
  Fin.cons t.last t.args

theorem NativeBishopCRForceTerm.sum_all_orders_eq_weight (t : NativeBishopCRForceTerm) :
    (∑ i,(t.allWords i).length)=t.weight := by
  simp only [NativeBishopCRForceTerm.allWords,NativeBishopCRForceTerm.weight,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  exact Nat.add_comm _ _

theorem native_bishop_CR_two_orders_le_total
    {ι : Type*} [Fintype ι] (orders : ι→ℕ) {i j : ι} (hij : i≠j) :
    orders i+orders j≤∑ k,orders k := by
  classical
  simpa [hij] using (Finset.sum_le_sum_of_subset_of_nonneg (f:=orders)
    (t:=Finset.univ) (Finset.subset_univ ({i,j}:Finset ι)) (fun _ _ _=>Nat.zero_le _))

theorem native_bishop_CR_each_order_le_of_positive_slots
    {ι : Type*} [Fintype ι] [Nontrivial ι] (orders : ι→ℕ) (m : ℕ)
    (hpos : ∀ i,0<orders i) (hs : (∑ i,orders i)≤m+1) (i : ι) : orders i≤m := by
  obtain ⟨j,hji⟩ := exists_ne i
  have h := (native_bishop_CR_two_orders_le_total orders hji.symm).trans hs
  have hj := hpos j
  omega

theorem NativeBishopCRForceTerm.profile_separates_high_orders
    (t : NativeBishopCRForceTerm) (m : ℕ) (hm : 4≤m) (hP : t.profile (m+1)) :
    (∀ i,0<(t.allWords i).length ∧ (t.allWords i).length≤m) ∧
      ∀ ⦃i j⦄,i≠j→(t.allWords i).length≤m-2 ∨ (t.allWords j).length≤m-2 := by
  have hdeg := hP.1
  have hPos (i : Fin (t.degree+1)) : 0<(t.allWords i).length :=
    Fin.cases (by simpa [NativeBishopCRForceTerm.allWords] using hP.2.2.1)
      (fun k=>by simpa [NativeBishopCRForceTerm.allWords] using hP.2.1 k) i
  letI : Nontrivial (Fin (t.degree+1)) :=
    ⟨0,⟨1,by omega⟩,fun h=>by have hh := congrArg Fin.val h; simp at hh⟩
  have hSum : (∑ i,(t.allWords i).length)=m+1 :=
    t.sum_all_orders_eq_weight.trans hP.2.2.2
  refine ⟨fun i=>⟨hPos i,native_bishop_CR_each_order_le_of_positive_slots
    (fun j=>(t.allWords j).length) m hPos hSum.le i⟩,?_⟩
  intro i j hij
  have h := (native_bishop_CR_two_orders_le_total (fun k=>(t.allWords k).length) hij).trans hSum.le
  omega

#print axioms NativeBishopCRForceTerm.profile_separates_high_orders
end CannasHarness.Smooth.Ch11HoferNativeBubble
