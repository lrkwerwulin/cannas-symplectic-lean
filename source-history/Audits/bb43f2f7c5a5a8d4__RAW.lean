import CannasHarness.HW23ZeroExtDerivComparison
import CannasHarness.HW23ModelOneExtDeriv

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff BigOperators
open ExteriorAlgebra ContinuousAlternatingMap
open CannasHarness.HW23

namespace CannasHarness.HW23.RawD

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction Circle M]

theorem degree_zero_literal
    (h : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))
    (a b : formDegree I M (invariantForms I M) 0) (p : M) :
    (exteriorOnZero I M h a).val p =
      ι ℝ (mfderiv I 𝓘(ℝ,ℝ) (fun q : M => ExteriorAlgebra.algebraMapInv (a.val.val q))
        p).toLinearMap ∧
    (exteriorOnZero I M h a).val p ∈ ⋀[ℝ]^1 (Module.Dual ℝ (TangentSpace I p)) ∧
    (exteriorOnZero I M h (scalarFormMul I M a b)).val p =
      (exteriorOnZero I M h a).val p * b.val.val p +
        a.val.val p * (exteriorOnZero I M h b).val p := by
  refine ⟨rfl,exteriorOnZero_degree I M h a p,?_⟩
  exact congrArg (fun x : invariantForms I M => x.val p) (exteriorOnZero_leibniz I M h a b)

variable {J : Type*} [Fintype J]
theorem degree_one_coordinate_literal
    (e : J → E) (ε : J → E →L[ℝ] ℝ) (dual : ∀ v : E, ∑ i, ε i v • e i = v)
    (alpha : E → E →L[ℝ] ℝ) (p : E) (hw : DifferentiableAt ℝ alpha p)
    (v : Fin 2 → E) :
    evaluateTwo (v 0) (v 1) (∑ i, ι ℝ (ε i).toLinearMap *
      ι ℝ (fderiv ℝ alpha p (e i)).toLinearMap) =
    extDeriv (fun q : E => ofSubsingleton ℝ E ℝ (0 : Fin 1) (alpha q)) p v :=
  localOneD_matches_extDeriv e ε dual alpha p hw v

#print axioms degree_zero_literal
#print axioms degree_one_coordinate_literal
end CannasHarness.HW23.RawD
