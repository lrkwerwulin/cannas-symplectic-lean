import CannasHarness.HW23ExteriorSigns
import Mathlib.Data.Matrix.Basic

/-! Canonical insertion into the same exterior algebra as HW23 1(a).
The universal map into upper triangular matrices constructs the operator
without importing a different exterior algebra or presupposing a Leibniz law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open ExteriorAlgebra
namespace CannasHarness.HW23

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

abbrev EA (V : Type*) [AddCommGroup V] [Module ℝ V] := ExteriorAlgebra ℝ V

def parity : EA V →ₐ[ℝ] EA V := ExteriorAlgebra.map (-LinearMap.id)

theorem parity_ι (w : V) : parity (ι ℝ w) = -ι ℝ w := by
  simp [parity]

private def matGen (ell : Module.Dual ℝ V) : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (EA V) where
  toFun w := Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then -(ι ℝ w) else algebraMap ℝ (EA V) (ell w)
    else
      if j = 0 then 0 else ι ℝ w
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, add_comm]
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply, Algebra.algebraMap_eq_smul_one,
      mul_smul]

private theorem matGen_sq (ell : Module.Dual ℝ V) (w : V) :
    matGen ell w * matGen ell w = 0 := by
  obtain ⟨h00,h01,h10,h11⟩ := Matrix.two_mul_expl (matGen ell w) (matGen ell w)
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [matGen, ExteriorAlgebra.ι_sq_zero] using h00
  · simpa [matGen, Algebra.commutes (ell w) (ι ℝ w)] using h01
  · simpa [matGen] using h10
  · simpa [matGen, ExteriorAlgebra.ι_sq_zero] using h11

private def insertMat (ell : Module.Dual ℝ V) :
    EA V →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (EA V) :=
  ExteriorAlgebra.lift ℝ ⟨matGen ell,matGen_sq ell⟩

def fibreInsert (ell : Module.Dual ℝ V) : EA V →ₗ[ℝ] EA V where
  toFun x := insertMat ell x 0 1
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

theorem fibreInsert_scalar (ell : Module.Dual ℝ V) (r : ℝ) :
    fibreInsert ell (algebraMap ℝ (EA V) r) = 0 := by
  simp [fibreInsert, (insertMat ell).commutes, Matrix.algebraMap_matrix_apply]

theorem fibreInsert_gen (ell : Module.Dual ℝ V) (w : V) :
    fibreInsert ell (ι ℝ w) = algebraMap ℝ (EA V) (ell w) := by
  simp [fibreInsert, insertMat, matGen]

private theorem insertMat_diags (ell : Module.Dual ℝ V) (a : EA V) :
    insertMat ell a 0 0 = parity a ∧ insertMat ell a 1 0 = 0 ∧ insertMat ell a 1 1 = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [(insertMat ell).commutes, parity, Matrix.algebraMap_matrix_apply]
  | ι w => simp [insertMat,matGen,parity_ι]
  | add a b ha hb =>
    simp only [map_add, Matrix.add_apply,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2,add_zero,
      and_self]
  | mul a b ha hb =>
    rw [map_mul]
    obtain ⟨h00,_,h10,h11⟩ := Matrix.two_mul_expl (insertMat ell a) (insertMat ell b)
    simp [h00,h10,h11,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2]

theorem fibreInsert_mul (ell : Module.Dual ℝ V) (a b : EA V) :
    fibreInsert ell (a*b) = fibreInsert ell a * b + parity a * fibreInsert ell b := by
  change insertMat ell (a*b) 0 1 = insertMat ell a 0 1 * b + parity a * insertMat ell b 0 1
  rw [map_mul, (Matrix.two_mul_expl _ _).2.1, (insertMat_diags ell a).1,
    (insertMat_diags ell b).2.2, add_comm]

theorem parity_homogeneous {i : ℕ} {a : EA V} (ha : a ∈ ⋀[ℝ]^i V) :
    parity a = (-1:ℝ)^i • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [parity]
  | add x y _ _ _ hx hy => rw [map_add, smul_add, hx, hy]
  | mem_mul m hm k x _ ih =>
    obtain ⟨w,rfl⟩ := hm
    rw [map_mul, parity_ι, ih, neg_mul, mul_smul_comm, pow_succ, mul_smul, neg_one_smul, smul_neg]

theorem fibreInsert_super (ell : Module.Dual ℝ V) {i : ℕ} {a : EA V}
    (ha : a ∈ ⋀[ℝ]^i V) (b : EA V) :
    fibreInsert ell (a*b) = fibreInsert ell a * b + (-1:ℝ)^i • (a * fibreInsert ell b) := by
  rw [fibreInsert_mul, parity_homogeneous ha, smul_mul_assoc]

theorem fibreInsert_zero_degree (ell : Module.Dual ℝ V) {a : EA V}
    (ha : a ∈ ⋀[ℝ]^0 V) : fibreInsert ell a = 0 := by
  change a ∈ _ ^ 0 at ha
  rw [pow_zero] at ha
  obtain ⟨r,rfl⟩ := Submodule.mem_one.mp ha
  exact fibreInsert_scalar ell r

theorem fibreInsert_degree (ell : Module.Dual ℝ V) {i : ℕ} {a : EA V}
    (ha : a ∈ ⋀[ℝ]^i V) : fibreInsert ell a ∈ ⋀[ℝ]^(i-1) V := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [fibreInsert_scalar]; exact Submodule.zero_mem _
  | add x y k _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul m hm k x hx ih =>
    obtain ⟨w,rfl⟩ := hm
    rw [fibreInsert_mul, fibreInsert_gen, parity_ι, ← Algebra.smul_def, neg_mul]
    apply Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
    apply Submodule.neg_mem
    cases k with
    | zero => rw [fibreInsert_zero_degree ell hx,mul_zero]; exact Submodule.zero_mem _
    | succ k =>
      simpa [Nat.add_comm] using fibre_wedge (show ι ℝ w ∈ ⋀[ℝ]^1 V from by
        unfold exteriorPower; rw [pow_one]; exact ⟨w,rfl⟩) ih

theorem parity_natural (f : V →ₗ[ℝ] W) (a : EA V) :
    ExteriorAlgebra.map f (parity a) = parity (ExteriorAlgebra.map f a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [parity]
  | ι v => simp [parity]
  | add a b ha hb => simp [ha,hb]
  | mul a b ha hb => simp [ha,hb]

theorem fibreInsert_natural (f : V →ₗ[ℝ] W) (ell : Module.Dual ℝ W) (a : EA V) :
    ExteriorAlgebra.map f (fibreInsert (ell.comp f) a) =
      fibreInsert ell (ExteriorAlgebra.map f a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [fibreInsert_scalar]
  | ι v => simp [fibreInsert_gen]
  | add a b ha hb => simp [ha,hb]
  | mul a b ha hb =>
    simp [fibreInsert_mul, ha, hb, parity_natural]

#print axioms parity_ι
#print axioms fibreInsert_scalar
#print axioms fibreInsert_gen
#print axioms fibreInsert_mul
#print axioms parity_homogeneous
#print axioms fibreInsert_super
#print axioms fibreInsert_zero_degree
#print axioms fibreInsert_degree
#print axioms parity_natural
#print axioms fibreInsert_natural

end CannasHarness.HW23
