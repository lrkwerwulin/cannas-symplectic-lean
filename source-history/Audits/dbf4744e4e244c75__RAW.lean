import CannasHarness.HW23CircleOrbitInsertion

/-! Specify the native action, same invariant exterior tensor, total
degree, and extension of insertion independently of the provider. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff TensorProduct
open Polynomial ExteriorAlgebra
open CannasHarness.HW23

namespace CannasHarness.HW23.RawInsertion
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction Circle M]

def degree (m : ℕ) :
    Submodule ℝ ((invariantForms I M) ⊗[ℝ] Polynomial ℂ) :=
  Submodule.span ℝ {t | ∃ (i j : ℕ) (a : invariantForms I M) (c : ℂ),
    i + 2*j = m ∧ (∀ p : M, a.val p ∈ ⋀[ℝ]^i (Module.Dual ℝ (TangentSpace I p))) ∧
      t = a ⊗ₜ[ℝ] monomial j c}

variable
  (h : ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (fun tp : ℝ × M => Circle.exp tp.1 • tp.2))
  (ht : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))

theorem contraction_cartesian_original (m n : ℕ) (a b : (invariantForms I M) ⊗[ℝ] Polynomial ℂ)
    (ha : a ∈ degree I M m) (hb : b ∈ degree I M n) :
    actualOrbitInsertion I M h ht a ∈ degree I M (m+1) ∧
    actualOrbitInsertion I M h ht (a*b) = actualOrbitInsertion I M h ht a * b +
      (-1:ℝ)^m • (a * actualOrbitInsertion I M h ht b) :=
  ⟨actualOrbitInsertion_degree I M h ht ha,actualOrbitInsertion_super I M h ht ha hb⟩

omit [IsManifold I 1 M] in
include h ht in
theorem rotation_transports_exact_velocity (z : Circle) (p : M) :
    mfderiv I I (fun q : M => z • q) p
      (mfderiv 𝓘(ℝ,ℝ) I (fun t : ℝ => Circle.exp t • p) 0 (1:ℝ)) =
    mfderiv 𝓘(ℝ,ℝ) I (fun t : ℝ => Circle.exp t • (z • p)) 0 (1:ℝ) :=
  circleOrbitField_related I M h ht z p

omit [IsManifold I 1 M] in
theorem on_a_covector_in_an_actual_fibre (p : M) (w : Module.Dual ℝ (TangentSpace I p)) :
    fibreInsert (evaluateTangent I M (circleOrbitField I M p)) (ι ℝ w) =
      algebraMap ℝ (ExteriorAlgebra ℝ (Module.Dual ℝ (TangentSpace I p)))
        (w (mfderiv 𝓘(ℝ,ℝ) I (fun t : ℝ => Circle.exp t • p) 0 (1:ℝ))) :=
  fibreInsert_gen _ _

#print axioms contraction_cartesian_original
#print axioms rotation_transports_exact_velocity
#print axioms on_a_covector_in_an_actual_fibre
end CannasHarness.HW23.RawInsertion
