import CannasHarness.HW23ActualCartanDifferentialSquare

/-! Complex scalars act on the actual original right polynomial factor,
without changing the real tensor product or the exterior-form factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
open scoped TensorProduct
open Polynomial

namespace CannasHarness.HW23ComplexScalar
open HW23

variable {A : Type*} [Ring A] [Algebra ℝ A]

def complexCoefficients : ℂ →+* (A ⊗[ℝ] Polynomial ℂ) :=
  (Algebra.TensorProduct.includeRight : Polynomial ℂ →ₐ[ℝ]
    (A ⊗[ℝ] Polynomial ℂ)).toRingHom.comp Polynomial.C

scoped instance originalComplexTensorModule : Module ℂ (A ⊗[ℝ] Polynomial ℂ) :=
  Module.compHom _ (complexCoefficients (A := A))

theorem complex_smul_tmul (z : ℂ) (a : A) (p : Polynomial ℂ) :
    z • (a ⊗ₜ[ℝ] p) = a ⊗ₜ[ℝ] (z • p) := by
  change ((1 : A) ⊗ₜ[ℝ] C z) * (a ⊗ₜ[ℝ] p) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,C_mul']

theorem complex_smul_pure (g : ℕ → Submodule ℝ A) {k : ℕ}
    (z : ℂ) {t : A ⊗[ℝ] Polynomial ℂ} (ht : t ∈ HW23.pure g k) :
    z • t ∈ HW23.pure g k := by
  unfold HW23.pure at ht
  refine Submodule.span_induction (p := fun t _ => z • t ∈ HW23.pure g k)
    ?_ ?_ ?_ ?_ ht
  · rintro t ⟨i,j,a,c,hn,ha,rfl⟩
    subst k
    rw [complex_smul_tmul,Polynomial.smul_monomial,smul_eq_mul]
    exact pure_monomial g ha j (z*c)
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    change complexCoefficients (A := A) z * (r • x) ∈ HW23.pure g k
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

theorem ordinaryTimesOne_smul_complex (d : A →ₗ[ℝ] A) (z : ℂ)
    (t : A ⊗[ℝ] Polynomial ℂ) :
    ordinaryTimesOne d (z • t) = z • ordinaryTimesOne d t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul a p =>
    rw [complex_smul_tmul,ordinaryTimesOne_tmul,ordinaryTimesOne_tmul,complex_smul_tmul]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem insertTimesX_smul_complex (c : A →ₗ[ℝ] A) (z : ℂ)
    (t : A ⊗[ℝ] Polynomial ℂ) :
    insertTimesX c (z • t) = z • insertTimesX c t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul a p =>
    rw [complex_smul_tmul,insertTimesX_tmul,insertTimesX_tmul,complex_smul_tmul,
      mul_smul_comm]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

/-- The same real homogeneous subset with the canonical complex scalar structure. -/
def complexPure (g : ℕ → Submodule ℝ A) (n : ℕ) : Submodule ℂ (A ⊗[ℝ] Polynomial ℂ) where
  carrier := HW23.pure g n
  zero_mem' := (HW23.pure g n).zero_mem
  add_mem' := (HW23.pure g n).add_mem
  smul_mem' := fun z _ h => complex_smul_pure g z h

/-- Complex-linear restriction of scalars is definitionally the original real
tensor operator. This does not change the geometric maps applied to the form. -/
def complexCartanLinearization (d c : A →ₗ[ℝ] A) :
    (A ⊗[ℝ] Polynomial ℂ) →ₗ[ℂ] (A ⊗[ℝ] Polynomial ℂ) where
  toFun := ordinaryTimesOne d - insertTimesX c
  map_add' := (ordinaryTimesOne d - insertTimesX c).map_add
  map_smul' z t := by
    change ordinaryTimesOne d (z • t) - insertTimesX c (z • t) =
      z • (ordinaryTimesOne d t - insertTimesX c t)
    rw [ordinaryTimesOne_smul_complex,insertTimesX_smul_complex,smul_sub]

#print axioms complex_smul_tmul
#print axioms complex_smul_pure
#print axioms ordinaryTimesOne_smul_complex
#print axioms insertTimesX_smul_complex

end CannasHarness.HW23ComplexScalar
