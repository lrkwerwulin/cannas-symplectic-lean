import CannasHarness.HW23LocalOneNaturality

/-! For every pure exterior degree, genuine iterated insertion
on original vectors separates elements. The proof is by the
finite-frame Euler operator, without assuming a graded/exterior
alternating comparison or converting the underlying exterior algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {J : Type*} [Fintype J]

def eulerContractions (e : J → E) (ε : J → E →L[ℝ] ℝ) :
    EA (Module.Dual ℝ E) →ₗ[ℝ] EA (Module.Dual ℝ E) :=
  ∑ i, (LinearMap.mulLeft ℝ (ι ℝ (ε i).toLinearMap)).comp (fibreInsert (evalVector (e i)))

theorem eulerContractions_formula (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (a : EA (Module.Dual ℝ E)) :
    eulerContractions e ε a = ∑ i, ι ℝ (ε i).toLinearMap * fibreInsert (evalVector (e i)) a := by
  simp [eulerContractions,LinearMap.sum_apply]

theorem eulerContractions_prepend (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (hr : ∀ v : E, ∑ i, ε i v • e i = v)
    (w : Module.Dual ℝ E) (a : EA (Module.Dual ℝ E)) :
    eulerContractions e ε (ι ℝ w * a) = ι ℝ w * a + ι ℝ w * eulerContractions e ε a := by
  have hw : ∑ i, w (e i) • ι ℝ (ε i).toLinearMap = ι ℝ w := by
    simp_rw [← map_smul]
    rw [← map_sum,coframe_reconstruct e ε hr]
  have hv (i : J) :
      ι ℝ (ε i).toLinearMap * fibreInsert (evalVector (e i)) (ι ℝ w * a) =
        (w (e i) • ι ℝ (ε i).toLinearMap) * a +
          ι ℝ w * (ι ℝ (ε i).toLinearMap * fibreInsert (evalVector (e i)) a) := by
    have he : ι ℝ (ε i).toLinearMap * ι ℝ w = -(ι ℝ w * ι ℝ (ε i).toLinearMap) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    rw [fibreInsert_mul,fibreInsert_gen,parity_ι,neg_mul,← sub_eq_add_neg,mul_sub]
    change ι ℝ (ε i).toLinearMap *
        (algebraMap ℝ _ (w (e i)) * a) -
        ι ℝ (ε i).toLinearMap * (ι ℝ w * fibreInsert (evalVector (e i)) a) = _
    rw [← mul_assoc (ι ℝ (ε i).toLinearMap) (algebraMap ℝ _ (w (e i))),
      ← Algebra.commutes (w (e i)), ← Algebra.smul_def,
      ← mul_assoc (ι ℝ (ε i).toLinearMap) (ι ℝ w),he,neg_mul,sub_neg_eq_add,mul_assoc]
  rw [eulerContractions_formula,eulerContractions_formula]
  simp only [hv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hw]

theorem eulerContractions_degree (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (hr : ∀ v : E, ∑ i, ε i v • e i = v)
    {k : ℕ} {a : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) :
    eulerContractions e ε a = (k:ℝ) • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [eulerContractions_formula,fibreInsert_scalar]
  | add x y i _ _ hx hy => rw [map_add,smul_add,hx,hy]
  | mem_mul x hx i y _ ih =>
    obtain ⟨w,rfl⟩ := hx
    rw [eulerContractions_prepend e ε hr,ih,mul_smul_comm,Nat.cast_succ,add_smul,one_smul,add_comm]

def evaluateExteriorTuple (n : ℕ) : (Fin n → E) → EA (Module.Dual ℝ E) → ℝ :=
  match n with
  | 0 => fun _ a => algebraMapInv a
  | k+1 => fun u a => evaluateExteriorTuple k (Fin.tail u) (fibreInsert (evalVector (u 0)) a)

theorem evaluateExteriorTuple_natural (f : E →ₗ[ℝ] F) (n : ℕ)
    (u : Fin n → E) (a : EA (Module.Dual ℝ F)) :
    evaluateExteriorTuple n u (ExteriorAlgebra.map f.dualMap a) =
      evaluateExteriorTuple n (f ∘ u) a := by
  induction n generalizing a with
  | zero => exact augment_natural _ a
  | succ n ih =>
    have h : (evalVector (u 0)).comp f.dualMap = evalVector (f (u 0)) := by
      ext w; rfl
    change evaluateExteriorTuple n (Fin.tail u) (fibreInsert (evalVector (u 0))
      (ExteriorAlgebra.map f.dualMap a)) =
        evaluateExteriorTuple n (Fin.tail (f ∘ u)) (fibreInsert (evalVector (f (u 0))) a)
    rw [← fibreInsert_natural,h]
    exact ih (Fin.tail u) _

theorem evaluateExteriorTuple_separates (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (hr : ∀ v : E, ∑ i, ε i v • e i = v)
    {k : ℕ} {a b : EA (Module.Dual ℝ E)} (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E))
    (hb : b ∈ ⋀[ℝ]^k (Module.Dual ℝ E))
    (h : ∀ u : Fin k → E, evaluateExteriorTuple k u a = evaluateExteriorTuple k u b) :
    a = b := by
  induction k generalizing a b with
  | zero =>
    unfold exteriorPower at ha hb
    rw [pow_zero] at ha hb
    obtain ⟨r,rfl⟩ := Submodule.mem_one.mp ha
    obtain ⟨s,rfl⟩ := Submodule.mem_one.mp hb
    have he := h (fun i : Fin 0 => Fin.elim0 i)
    change algebraMapInv (algebraMap ℝ _ r : EA (Module.Dual ℝ E)) =
      algebraMapInv (algebraMap ℝ _ s : EA (Module.Dual ℝ E)) at he
    have eq : r = s := by
      simpa only [algebraMap_leftInverse _ _] using he
    rw [eq]
  | succ k ih =>
    have hι (v : E) : fibreInsert (evalVector v) a = fibreInsert (evalVector v) b := by
      apply ih (fibreInsert_degree _ ha) (fibreInsert_degree _ hb)
      intro u
      simpa only [evaluateExteriorTuple,Fin.tail_cons,Fin.cons_zero] using h (Fin.cons v u)
    have hE : eulerContractions e ε a = eulerContractions e ε b := by
      simp only [eulerContractions_formula,hι]
    rw [eulerContractions_degree e ε hr ha,eulerContractions_degree e ε hr hb] at hE
    exact (smul_right_injective _ (by exact_mod_cast Nat.succ_ne_zero k : (↑(k+1):ℝ) ≠ 0)) hE

#print axioms eulerContractions_formula
#print axioms eulerContractions_prepend
#print axioms eulerContractions_degree
#print axioms evaluateExteriorTuple_natural
#print axioms evaluateExteriorTuple_separates

end CannasHarness.HW23
