import CannasHarness.HW23AllDegreeExteriorSeparation
import CannasHarness.HW23FiniteManifoldOneExterior

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
open CannasHarness.HW23
namespace CannasHarness.HW23.RawAnyDegree
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actual_pairings_detect_every_pure_degree (k : ℕ)
    (a b : ExteriorAlgebra ℝ (Module.Dual ℝ E))
    (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (hb : b ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) :
    (∀ u : Fin k → E, evaluateExteriorTuple k u a = evaluateExteriorTuple k u b) ↔ a = b :=
  ⟨evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution ha hb,
    fun h u => congrArg (evaluateExteriorTuple k u) h⟩

omit [FiniteDimensional ℝ E] in
theorem actual_pairing_pullback (k : ℕ) (g : E →ₗ[ℝ] F) (u : Fin k → E)
    (a : ExteriorAlgebra ℝ (Module.Dual ℝ F)) :
    evaluateExteriorTuple k u (ExteriorAlgebra.map g.dualMap a) =
      evaluateExteriorTuple k (fun i => g (u i)) a :=
  evaluateExteriorTuple_natural g k u a

#print axioms actual_pairings_detect_every_pure_degree
#print axioms actual_pairing_pullback
end CannasHarness.HW23.RawAnyDegree
