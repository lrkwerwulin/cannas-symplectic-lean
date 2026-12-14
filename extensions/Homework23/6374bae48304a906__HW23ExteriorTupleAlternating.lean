import CannasHarness.HW23AllDegreeExteriorSeparation

/-! The all-degree pairing by genuine iterated insertion is an alternating map
on original tangent vectors. No grading/splitting hypothesis on its argument
is required for alternation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open ExteriorAlgebra
namespace CannasHarness.HW23

section Insertion
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem fibreInsert_covector_add (l m : Module.Dual ℝ V) (a : EA V) :
    fibreInsert (l + m) a = fibreInsert l a + fibreInsert m a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [fibreInsert_scalar]
  | ι w => simp [fibreInsert_gen]
  | add a b ha hb => simp only [map_add,ha,hb]; abel
  | mul a b ha hb => simp only [fibreInsert_mul,ha,hb,add_mul,mul_add]; abel

theorem fibreInsert_covector_smul (r : ℝ) (l : Module.Dual ℝ V) (a : EA V) :
    fibreInsert (r • l) a = r • fibreInsert l a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap s => simp [fibreInsert_scalar]
  | ι w => simp only [fibreInsert_gen,LinearMap.smul_apply,Algebra.smul_def,map_mul,
      Algebra.algebraMap_self_apply]
  | add a b ha hb => simp only [map_add,ha,hb,smul_add]
  | mul a b ha hb => simp only [fibreInsert_mul,ha,hb,smul_mul_assoc,mul_smul_comm,smul_add]

theorem parity_fibreInsert (l : Module.Dual ℝ V) (a : EA V) :
    parity (fibreInsert l a) = -fibreInsert l (parity a) := by
  have h : l.comp (-LinearMap.id : V →ₗ[ℝ] V) = (-1 : ℝ) • l := by ext v; simp
  have eq := fibreInsert_natural (-LinearMap.id : V →ₗ[ℝ] V) l a
  change parity (fibreInsert (l.comp (-LinearMap.id)) a) = fibreInsert l (parity a) at eq
  rw [h,fibreInsert_covector_smul,map_smul,neg_one_smul] at eq
  rw [← eq,neg_neg]

theorem fibreInsert_anticommute (l m : Module.Dual ℝ V) (a : EA V) :
    fibreInsert l (fibreInsert m a) = -fibreInsert m (fibreInsert l a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [fibreInsert_scalar]
  | ι w => simp [fibreInsert_gen,fibreInsert_scalar]
  | add a b ha hb => simp only [map_add,ha,hb,neg_add]
  | mul a b ha hb =>
    simp only [fibreInsert_mul,map_add,ha,hb,parity_fibreInsert,neg_mul,mul_neg,neg_add]
    abel

theorem fibreInsert_squared_zero (l : Module.Dual ℝ V) (a : EA V) :
    fibreInsert l (fibreInsert l a) = 0 := by
  have h : (2 : ℝ) • fibreInsert l (fibreInsert l a) = 0 := by
    rw [two_smul]
    have e := fibreInsert_anticommute l l a
    nth_rw 1 [e]
    simp
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end Insertion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def evaluateExteriorTupleLinear (n : ℕ) (u : Fin n → E) : EA (Module.Dual ℝ E) →ₗ[ℝ] ℝ :=
  match n with
  | 0 => (algebraMapInv : EA (Module.Dual ℝ E) →ₐ[ℝ] ℝ).toLinearMap
  | k+1 => (evaluateExteriorTupleLinear k (Fin.tail u)).comp (fibreInsert (evalVector (u 0)))

theorem evaluateExteriorTupleLinear_apply (n : ℕ) (u : Fin n → E) (a : EA (Module.Dual ℝ E)) :
    evaluateExteriorTupleLinear n u a = evaluateExteriorTuple n u a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (Fin.tail u) (fibreInsert (evalVector (u 0)) a)

theorem evaluateExteriorTuple_repeat_of_insert (n : ℕ) (u : Fin n → E)
    (i : Fin n) (a : EA (Module.Dual ℝ E)) :
    evaluateExteriorTuple n u (fibreInsert (evalVector (u i)) a) = 0 := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [evaluateExteriorTuple,fibreInsert_squared_zero]
      rw [← evaluateExteriorTupleLinear_apply,map_zero]
    · simp only [evaluateExteriorTuple]
      rw [fibreInsert_anticommute (evalVector (u 0)), ← evaluateExteriorTupleLinear_apply,
        map_neg,evaluateExteriorTupleLinear_apply]
      have e := ih (Fin.tail u) j (fibreInsert (evalVector (u 0)) a)
      exact neg_eq_zero.mpr e

theorem evaluateExteriorTuple_repeat (n : ℕ) (u : Fin n → E) {i j : Fin n}
    (h : u i = u j) (hne : i ≠ j) (a : EA (Module.Dual ℝ E)) :
    evaluateExteriorTuple n u a = 0 := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert h hne
    refine Fin.cases ?_ (fun x => ?_) i
    · refine Fin.cases ?_ (fun y he _ => ?_) j
      · exact fun _ hne => False.elim (hne rfl)
      · simp only [evaluateExteriorTuple]
        rw [he]
        exact evaluateExteriorTuple_repeat_of_insert n (Fin.tail u) y a
    · refine Fin.cases ?_ (fun y he hn => ?_) j
      · intro he _
        simp only [evaluateExteriorTuple]
        rw [← he]
        exact evaluateExteriorTuple_repeat_of_insert n (Fin.tail u) x a
      · exact ih (Fin.tail u) he (fun hxy => hn (congrArg Fin.succ hxy)) _

theorem evaluateExteriorTuple_update_add (n : ℕ) (u : Fin n → E) (i : Fin n)
    (v w : E) (a : EA (Module.Dual ℝ E)) :
    evaluateExteriorTuple n (Function.update u i (v+w)) a =
      evaluateExteriorTuple n (Function.update u i v) a +
      evaluateExteriorTuple n (Function.update u i w) a := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [evaluateExteriorTuple, Function.update_self,Fin.tail_update_zero]
      have e : evalVector (v+w) = evalVector v + evalVector w := by ext l; exact l.map_add v w
      rw [e,fibreInsert_covector_add,← evaluateExteriorTupleLinear_apply,map_add]
      simp only [evaluateExteriorTupleLinear_apply]
    · simp only [evaluateExteriorTuple,Function.update_of_ne (Fin.succ_ne_zero _).symm,
        Fin.tail_update_succ]
      exact ih (Fin.tail u) j _

theorem evaluateExteriorTuple_update_smul (n : ℕ) (u : Fin n → E) (i : Fin n)
    (r : ℝ) (v : E) (a : EA (Module.Dual ℝ E)) :
    evaluateExteriorTuple n (Function.update u i (r • v)) a =
      r • evaluateExteriorTuple n (Function.update u i v) a := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [evaluateExteriorTuple,Function.update_self,Fin.tail_update_zero]
      have e : evalVector (r • v) = r • evalVector v := by ext l; exact l.map_smul r v
      rw [e,fibreInsert_covector_smul,← evaluateExteriorTupleLinear_apply,map_smul,
        evaluateExteriorTupleLinear_apply]
    · simp only [evaluateExteriorTuple,Function.update_of_ne (Fin.succ_ne_zero _).symm,
        Fin.tail_update_succ]
      exact ih (Fin.tail u) j _

def exteriorTupleAlternating (n : ℕ) :
    EA (Module.Dual ℝ E) →ₗ[ℝ] E [⋀^Fin n]→ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun u => evaluateExteriorTuple n u a
      map_update_add' := by
        intro inst u i v w
        convert evaluateExteriorTuple_update_add n u i v w a
      map_update_smul' := by
        intro inst u i r v
        convert evaluateExteriorTuple_update_smul n u i r v a
      map_eq_zero_of_eq' := fun u i j h hn => evaluateExteriorTuple_repeat n u h hn a }
  map_add' a b := by
    ext u
    change evaluateExteriorTuple n u (a+b) =
      evaluateExteriorTuple n u a + evaluateExteriorTuple n u b
    simpa only [evaluateExteriorTupleLinear_apply] using (evaluateExteriorTupleLinear n u).map_add a b
  map_smul' r a := by
    ext u
    change evaluateExteriorTuple n u (r • a) = r • evaluateExteriorTuple n u a
    simpa only [evaluateExteriorTupleLinear_apply] using (evaluateExteriorTupleLinear n u).map_smul r a

theorem exteriorTupleAlternating_apply (n : ℕ) (a : EA (Module.Dual ℝ E)) (u : Fin n → E) :
    exteriorTupleAlternating n a u = evaluateExteriorTuple n u a := rfl

#print axioms fibreInsert_covector_add
#print axioms fibreInsert_covector_smul
#print axioms parity_fibreInsert
#print axioms fibreInsert_anticommute
#print axioms fibreInsert_squared_zero
#print axioms evaluateExteriorTupleLinear_apply
#print axioms evaluateExteriorTuple_repeat_of_insert
#print axioms evaluateExteriorTuple_repeat
#print axioms evaluateExteriorTuple_update_add
#print axioms evaluateExteriorTuple_update_smul
#print axioms exteriorTupleAlternating_apply

end CannasHarness.HW23
