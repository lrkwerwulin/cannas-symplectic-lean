import CannasHarness.HW23NativeOrdinaryDerivativeLinear
import CannasHarness.HW23CircleOrbitInsertion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Cannas da Silva, HW23 1(b), printed p. 197. The original polynomial
Cartan operator is the actual ordinary exterior derivative minus
insertion of the actual radian orbit field multiplied by the actual
polynomial X. The result holds on the entire pure total degree, not
only monomials. No square-zero assertion is made here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open ExteriorAlgebra Polynomial
open scoped BigOperators Manifold ContDiff TensorProduct
namespace CannasHarness.HW23

section AlgebraicTensor
variable {A : Type*} [Ring A] [Algebra ℝ A]

def ordinaryTimesOne (d : A →ₗ[ℝ] A) : A ⊗[ℝ] Polynomial ℂ →ₗ[ℝ] A ⊗[ℝ] Polynomial ℂ :=
  TensorProduct.map d LinearMap.id

theorem ordinaryTimesOne_tmul (d : A →ₗ[ℝ] A) (a : A) (p : Polynomial ℂ) :
    ordinaryTimesOne d (a ⊗ₜ[ℝ] p) = d a ⊗ₜ[ℝ] p := TensorProduct.map_tmul _ _ _ _

theorem ordinaryTimesOne_degree (g : ℕ → Submodule ℝ A)
    (d : A →ₗ[ℝ] A) (hd : ∀ {i a}, a ∈ g i → d a ∈ g (i+1))
    {n : ℕ} {α : A ⊗[ℝ] Polynomial ℂ} (hα : α ∈ pure g n) :
    ordinaryTimesOne d α ∈ pure g (n+1) := by
  unfold pure at hα
  refine Submodule.span_induction (p := fun a _ => ordinaryTimesOne d a ∈ pure g (n+1))
    ?_ ?_ ?_ ?_ hα
  · rintro a ⟨i,j,v,z,rfl,hv,rfl⟩
    rw [ordinaryTimesOne_tmul]
    exact Submodule.subset_span ⟨i+1,j,d v,z,by omega,hd hv,rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem ordinaryTimesOne_super (g : ℕ → Submodule ℝ A)
    (d : A →ₗ[ℝ] A)
    (hd : ∀ {i k a b}, a ∈ g i → b ∈ g k →
      d (a*b) = d a * b + (-1:ℝ)^i • (a * d b))
    {m n : ℕ} {α β : A ⊗[ℝ] Polynomial ℂ} (hα : α ∈ pure g m) (hβ : β ∈ pure g n) :
    ordinaryTimesOne d (α * β) =
      ordinaryTimesOne d α * β + (-1:ℝ)^m • (α * ordinaryTimesOne d β) := by
  unfold pure at hα hβ
  refine Submodule.span_induction₂ (p := fun a b _ _ => ordinaryTimesOne d (a*b) =
    ordinaryTimesOne d a * b + (-1:ℝ)^m • (a * ordinaryTimesOne d b))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hα hβ
  · rintro _ _ ⟨i,j,a,z,rfl,ha,rfl⟩ ⟨k,l,b,w,rfl,hb,rfl⟩
    simp only [Algebra.TensorProduct.tmul_mul_tmul,ordinaryTimesOne_tmul,hd ha hb,
      TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
    rw [pow_add,pow_mul (-1:ℝ) 2,neg_one_sq,one_pow,mul_one]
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

end AlgebraicTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IM ∞ M] in
theorem circleRotation_smooth_of_nativeTime
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (z : Circle) :
    ContMDiff IM IM ∞ (fun p : M => z • p) := by
  let f : M → ℝ × M := fun p => (Complex.arg (z : ℂ),p)
  have hf : ContMDiff IM ((IR).prod IM) ∞ f :=
    (contMDiff_const (c := Complex.arg (z : ℂ))).prodMk contMDiff_id
  have hEq : circleTime M ∘ f = fun p : M => z • p := by
    funext p
    change Circle.exp (Complex.arg (z : ℂ)) • p = z • p
    rw [Circle.exp_arg]
  exact hEq ▸ (h.comp hf)

omit [IsManifold IM ∞ M] in
theorem circleRotation_C2_of_nativeTime
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (z : Circle) :
    ContMDiff IM IM 2 (fun p : M => z • p) :=
  (contMDiff_infty.mp (circleRotation_smooth_of_nativeTime M h z)) 2

omit [IsManifold IM ∞ M] in
theorem circleRotation_MDifferentiable_of_nativeTime
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (z : Circle) :
    MDifferentiable IM IM (fun p : M => z • p) :=
  (circleRotation_smooth_of_nativeTime M h z).mdifferentiable (by simp)

#print axioms ordinaryTimesOne_tmul
#print axioms ordinaryTimesOne_degree
#print axioms ordinaryTimesOne_super
#print axioms circleRotation_smooth_of_nativeTime
#print axioms circleRotation_C2_of_nativeTime
#print axioms circleRotation_MDifferentiable_of_nativeTime

end CannasHarness.HW23
