import CannasHarness.Chapter30ActualCircleCurvatureHorizontal

/-! Exact finite-sum smoothness and exterior differentiation, in
the same all-chart native calculus, for the true coupling sum. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {E M I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}

private theorem actual_native_zero_form_isSmooth :
    (0 : Form E M k).IsSmooth := by
  intro p
  have h : Form.inChart (0 : Form E M k) p=fun _ => 0 := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [h]
  exact contDiffOn_const

theorem actual_native_form_add_isSmooth (A B : Form E M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).IsSmooth := by
  intro p
  have h : Form.inChart (A+B) p=Form.inChart A p+Form.inChart B p := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [h]
  exact (hA p).add (hB p)

theorem actual_native_finset_form_sum_smooth (s : Finset I) (A : I→Form E M k)
    (hA : ∀ i∈s, (A i).IsSmooth) : (∑ i∈s,A i).IsSmooth := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (actual_native_zero_form_isSmooth (E:=E) (M:=M) (k:=k))
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact actual_native_form_add_isSmooth _ _ (hA i (Finset.mem_insert_self i s))
        (ih fun j hj => hA j (Finset.mem_insert_of_mem hj))

private theorem actual_native_exterior_zero_form :
    Form.exteriorDerivative (0 : Form E M k)=0 := by
  let A : Form E M k := 0
  have hA : A.IsSmooth := actual_native_zero_form_isSmooth
  have h := actual_native_form_exterior_add A A hA hA
  change Form.exteriorDerivative ((0 : Form E M k)+0)=
    Form.exteriorDerivative (0 : Form E M k)+Form.exteriorDerivative (0 : Form E M k) at h
  rw [zero_add] at h
  have hh : Form.exteriorDerivative (0 : Form E M k)+0=
    Form.exteriorDerivative (0 : Form E M k)+Form.exteriorDerivative (0 : Form E M k) := by
    rw [add_zero]
    exact h
  exact (add_left_cancel hh).symm

theorem actual_native_exterior_finset_sum (s : Finset I) (A : I→Form E M k)
    (hA : ∀ i∈s, (A i).IsSmooth) :
    Form.exteriorDerivative (∑ i∈s,A i)=∑ i∈s,Form.exteriorDerivative (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (actual_native_exterior_zero_form (E:=E) (M:=M) (k:=k))
  | insert i s hi ih =>
      have hRest : ∀ j∈s, (A j).IsSmooth := fun j hj => hA j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hi,Finset.sum_insert hi,
        actual_native_form_exterior_add _ _ (hA i (Finset.mem_insert_self i s))
          (actual_native_finset_form_sum_smooth s A hRest),ih hRest]

theorem actual_native_finset_form_sum_eval₂ (s : Finset I) (A : I→Form E M 2) (p : M) (u v : E) :
    Form.eval₂ (∑ i∈s,A i) p u v=∑ i∈s,Form.eval₂ (A i) p u v := by
  unfold Form.eval₂
  rw [Finset.sum_apply]
  exact ContinuousAlternatingMap.sum_apply (fun i => A i p) ![u,v]

#print axioms actual_native_form_add_isSmooth
#print axioms actual_native_finset_form_sum_smooth
#print axioms actual_native_exterior_finset_sum
#print axioms actual_native_finset_form_sum_eval₂
end CannasHarness.Smooth.Ch30BookCircle
