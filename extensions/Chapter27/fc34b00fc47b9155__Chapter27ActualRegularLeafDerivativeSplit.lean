import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Function
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

variable {E Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A true continuous-linear right inverse comes from surjectivity;
there is no externally supplied splitting assumption. -/
theorem actual_surj_clm_right_inverse (A : E →L[ℝ] Y) (hA : Surjective A) :
    ∃ S : Y →L[ℝ] E, RightInverse S A := by
  obtain ⟨S,hS⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  exact ⟨S.toContinuousLinearMap,LinearMap.ext_iff.mp hS⟩

/-- A scalar or vector covector vanishing on the true tangent kernel
of the surjective constraint factors through the actual constraint. -/
theorem actual_ker_vanishing_iff_multiplier (A : E →L[ℝ] Y) (hA : Surjective A)
    (B : E →L[ℝ] Z) :
    (∀ v : E, A v = 0 → B v = 0) ↔ ∃ lam : Y →L[ℝ] Z, B = lam.comp A := by
  constructor
  · intro h
    obtain ⟨S,hS⟩ := actual_surj_clm_right_inverse A hA
    refine ⟨B.comp S,ContinuousLinearMap.ext fun v => ?_⟩
    have hA0 : A (v-S (A v))=0 := by rw [map_sub,hS (A v),sub_self]
    exact sub_eq_zero.mp ((map_sub B v (S (A v))).symm.trans (h _ hA0))
  · rintro ⟨lam,hlam⟩ v hv
    rw [hlam,ContinuousLinearMap.comp_apply,hv,map_zero]

omit [FiniteDimensional ℝ Y] in
/-- If the scalar derivative is not zero on the true constraint kernel,
the actual combined derivative to both target coordinates is surjective. -/
theorem actual_constraint_scalar_pair_surjective (A : E →L[ℝ] Y) (hA : Surjective A)
    (B : E →L[ℝ] ℝ) (hB : ∃ v : E, A v = 0 ∧ B v ≠ 0) :
    Surjective (A.prod B) := by
  obtain ⟨v,hv,h0⟩ := hB
  rintro ⟨y,t⟩
  obtain ⟨u,hu⟩ := hA y
  let s := (t-B u)/(B v)
  refine ⟨u+s•v,Prod.ext ?_ ?_⟩
  · change A (u+s•v)=y
    rw [map_add,map_smul,hu,hv,smul_zero,add_zero]
  · change B (u+s•v)=t
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ h0]
    abel

section DoubleDual
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- True finite-dimensional continuous double-dual evaluation; a Lagrange
multiplier on lower native covectors is a genuine lower Lie vector. -/
theorem actual_native_dual_multiplier_evaluation (lam : (D →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ X : D, ∀ L : D →L[ℝ] ℝ, lam L = L X := by
  let C : Module.Dual ℝ D →ₗ[ℝ] (D →L[ℝ] ℝ) :=
    { toFun := fun f => f.toContinuousLinearMap
      map_add' := fun f g => ContinuousLinearMap.ext fun _ => rfl
      map_smul' := fun t f => ContinuousLinearMap.ext fun _ => rfl }
  let T : Module.Dual ℝ D →ₗ[ℝ] ℝ := lam.toLinearMap.comp C
  let X := (Module.evalEquiv ℝ D).symm T
  refine ⟨X,fun L => ?_⟩
  have h := congrArg (fun Q : Module.Dual ℝ (Module.Dual ℝ D) => Q L.toLinearMap)
    ((Module.evalEquiv ℝ D).apply_symm_apply T)
  exact h.symm

end DoubleDual

#print axioms actual_surj_clm_right_inverse
#print axioms actual_ker_vanishing_iff_multiplier
#print axioms actual_constraint_scalar_pair_surjective
#print axioms actual_native_dual_multiplier_evaluation
end CannasHarness.Smooth.Ch27ActualRegularLeaf
