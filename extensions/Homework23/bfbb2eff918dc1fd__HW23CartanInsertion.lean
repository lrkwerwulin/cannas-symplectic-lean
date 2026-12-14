import CannasHarness.HW23InvariantContraction

/-! HW23 1(b): the contraction contribution of Cartan differentiation.
Insertion lowers the ordinary form degree by one (and vanishes on
degree zero); multiplication by the genuine X raises weight by two.
This file only additionally proves an assembly rule for an exterior
derivative with its ordinary grading and Leibniz facts. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open scoped TensorProduct ContDiff Manifold
open Polynomial

namespace CannasHarness.HW23

section Generic
variable {A : Type*} [Ring A] [Algebra ℝ A]

def insertTimesX (c : A →ₗ[ℝ] A) : A ⊗[ℝ] Polynomial ℂ →ₗ[ℝ] A ⊗[ℝ] Polynomial ℂ :=
  TensorProduct.map c (LinearMap.mulLeft ℝ X)

theorem insertTimesX_tmul (c : A →ₗ[ℝ] A) (a : A) (p : Polynomial ℂ) :
    insertTimesX c (a ⊗ₜ[ℝ] p) = c a ⊗ₜ[ℝ] (X*p) := TensorProduct.map_tmul _ _ _ _

theorem insertTimesX_degree (g : ℕ → Submodule ℝ A)
    (c : A →ₗ[ℝ] A) (hc : ∀ {i a}, a ∈ g i → c a ∈ g (i-1))
    (h0 : ∀ {a}, a ∈ g 0 → c a = 0)
    {n : ℕ} {α : A ⊗[ℝ] Polynomial ℂ} (hα : α ∈ pure g n) :
    insertTimesX c α ∈ pure g (n+1) := by
  unfold pure at hα
  refine Submodule.span_induction (p := fun a _ => insertTimesX c a ∈ pure g (n+1))
    ?_ ?_ ?_ ?_ hα
  · rintro a ⟨i,j,v,z,rfl,hv,rfl⟩
    rw [insertTimesX_tmul,X_mul_monomial]
    cases i with
    | zero => rw [h0 hv,TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    | succ i =>
      refine Submodule.subset_span ⟨i,j+1,c v,z,by omega,hc hv,rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem insertTimesX_super (g : ℕ → Submodule ℝ A)
    (c : A →ₗ[ℝ] A)
    (hc : ∀ {i a}, a ∈ g i → ∀ b, c (a*b) = c a * b + (-1:ℝ)^i • (a * c b))
    {m n : ℕ} {α β : A ⊗[ℝ] Polynomial ℂ} (hα : α ∈ pure g m) (hβ : β ∈ pure g n) :
    insertTimesX c (α * β) =
      insertTimesX c α * β + (-1:ℝ)^m • (α * insertTimesX c β) := by
  unfold pure at hα hβ
  refine Submodule.span_induction₂ (p := fun a b _ _ => insertTimesX c (a*b) =
    insertTimesX c a * b + (-1:ℝ)^m • (a * insertTimesX c b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hα hβ
  · rintro _ _ ⟨i,j,a,z,rfl,ha,rfl⟩ ⟨k,l,b,w,rfl,hb,rfl⟩
    simp only [Algebra.TensorProduct.tmul_mul_tmul, insertTimesX_tmul, hc ha,
      TensorProduct.add_tmul, ← TensorProduct.smul_tmul', mul_assoc]
    rw [pow_add, pow_mul (-1:ℝ) 2, neg_one_sq, one_pow, mul_one,
      mul_left_comm (monomial j z) X (monomial l w)]
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hx hy
    simp only [add_mul,map_add,smul_add,hx,hy]
    abel
  · intro x y z _ _ _ hx hy
    simp only [mul_add,map_add,smul_add,hx,hy]
    abel
  · intro r x y _ _ h
    simp only [smul_mul_assoc,map_smul,h,smul_add,smul_comm r]
  · intro r x y _ _ h
    simp only [mul_smul_comm,map_smul,h,smul_add,smul_comm r]

/-- This assembly lemma does not construct or postulate an exterior
derivative. It describes the remaining part required for 1(b). -/
theorem cartan_subtraction_super
    (g : ℕ → Submodule ℝ A) (d c : A ⊗[ℝ] Polynomial ℂ →ₗ[ℝ] A ⊗[ℝ] Polynomial ℂ)
    (h : ∀ (t : A ⊗[ℝ] Polynomial ℂ) (n : ℕ), t ∈ pure g n →
      d t ∈ pure g (n+1) ∧ c t ∈ pure g (n+1))
    (hd : ∀ {m n a b}, a ∈ pure g m → b ∈ pure g n →
      d (a*b) = d a * b + (-1:ℝ)^m • (a * d b))
    (hc : ∀ {m n a b}, a ∈ pure g m → b ∈ pure g n →
      c (a*b) = c a * b + (-1:ℝ)^m • (a * c b))
    {m n a b} (ha : a ∈ pure g m) (hb : b ∈ pure g n) :
    (d-c) a ∈ pure g (m+1) ∧
    (d-c) (a*b) = (d-c) a * b + (-1:ℝ)^m • (a * (d-c) b) := by
  constructor
  · exact Submodule.sub_mem _ (h a m ha).1 (h a m ha).2
  · simp only [LinearMap.sub_apply,hd ha hb,hc ha hb,sub_mul,mul_sub,smul_sub]
    abel

end Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction Circle M]
  (X' : (p : M) → TangentSpace I p)
  (hS : ContMDiff I I.tangent ∞ (fun p : M => (⟨p,X' p⟩ : TangentBundle I M)))
  (hX : RotationRelated I M X')

def nativeCartanInsertion : equivariant I M →ₗ[ℝ] equivariant I M :=
  insertTimesX (invariantInsert I M X' hS hX)

theorem nativeCartanInsertion_degree {m : ℕ} {a : equivariant I M} (ha : a ∈ totalDegree I M m) :
    nativeCartanInsertion I M X' hS hX a ∈ totalDegree I M (m+1) :=
  insertTimesX_degree _ _ (invariantInsert_degree I M X' hS hX)
    (invariantInsert_killZero I M X' hS hX) ha

theorem nativeCartanInsertion_super {m n : ℕ} {a b : equivariant I M}
    (ha : a ∈ totalDegree I M m) (hb : b ∈ totalDegree I M n) :
    nativeCartanInsertion I M X' hS hX (a*b) = nativeCartanInsertion I M X' hS hX a * b +
      (-1:ℝ)^m • (a * nativeCartanInsertion I M X' hS hX b) :=
  insertTimesX_super _ _ (invariantInsert_super I M X' hS hX) ha hb

#print axioms insertTimesX_tmul
#print axioms insertTimesX_degree
#print axioms insertTimesX_super
#print axioms cartan_subtraction_super
#print axioms nativeCartanInsertion_degree
#print axioms nativeCartanInsertion_super

end CannasHarness.HW23
