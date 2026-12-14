import CannasHarness.HW23ExteriorTupleAlternating
import CannasHarness.HW23FiniteManifoldOneExterior

/-! Evaluation of the actual finitely generated exterior algebra on real
tangent vectors is a native continuous alternating map, naturally for
arbitrary continuous linear pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem alternating_coframe_expansion (n : ℕ) (a : E [⋀^Fin n]→ₗ[ℝ] ℝ) (u : Fin n → E) :
    a u = ∑ b : Fin n → Fin (Module.finrank ℝ E),
      (∏ i, modelCoframe (b i) (u i)) * a (fun i => modelFrame (b i)) := by
  classical
  let c : ∀ i : Fin n, Fin (Module.finrank ℝ E) → E := fun i b =>
    modelCoframe b (u i) • modelFrame b
  have h := (a.toMultilinearMap).map_sum c
  simp only [c,modelCoframe_resolution] at h
  change a u = ∑ b : Fin n → Fin (Module.finrank ℝ E), a.toMultilinearMap
      (fun i => modelCoframe (b i) (u i) • modelFrame (b i)) at h
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem alternating_continuous_on_finite_model (n : ℕ) (a : E [⋀^Fin n]→ₗ[ℝ] ℝ) :
    Continuous (fun u : Fin n → E => a u) := by
  classical
  have eq : (fun u : Fin n → E => a u) = fun u =>
      ∑ b : Fin n → Fin (Module.finrank ℝ E),
        (∏ i, modelCoframe (b i) (u i)) * a (fun i => modelFrame (b i)) :=
    funext (alternating_coframe_expansion n a)
  rw [eq]
  refine continuous_finsetSum _ fun b _ => ?_
  refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) continuous_const
  exact (modelCoframe (b i)).continuous.comp (continuous_apply i)

def exteriorTupleContinuous (n : ℕ) : EA (Module.Dual ℝ E) →ₗ[ℝ] E [⋀^Fin n]→L[ℝ] ℝ where
  toFun a := { exteriorTupleAlternating n a with
    cont := alternating_continuous_on_finite_model n (exteriorTupleAlternating n a) }
  map_add' a b := by
    apply ContinuousAlternatingMap.ext
    intro u
    exact congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ => f u) ((exteriorTupleAlternating n).map_add a b)
  map_smul' r a := by
    apply ContinuousAlternatingMap.ext
    intro u
    exact congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ => f u) ((exteriorTupleAlternating n).map_smul r a)

theorem exteriorTupleContinuous_apply (n : ℕ) (a : EA (Module.Dual ℝ E)) (u : Fin n → E) :
    exteriorTupleContinuous n a u = evaluateExteriorTuple n u a := rfl

theorem exteriorTupleContinuous_natural [FiniteDimensional ℝ F] (f : E →L[ℝ] F) (n : ℕ)
    (a : EA (Module.Dual ℝ F)) :
    exteriorTupleContinuous n (ExteriorAlgebra.map f.toLinearMap.dualMap a) =
      (exteriorTupleContinuous n a).compContinuousLinearMap f := by
  apply ContinuousAlternatingMap.ext
  intro u
  simp only [exteriorTupleContinuous_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact evaluateExteriorTuple_natural f.toLinearMap n u a

theorem exteriorTupleContinuous_inj (n : ℕ) {a b : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E)) (hb : b ∈ ⋀[ℝ]^n (Module.Dual ℝ E))
    (h : exteriorTupleContinuous n a = exteriorTupleContinuous n b) :
    a = b :=
  evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution ha hb
    (fun u => congrArg (fun F : E [⋀^Fin n]→L[ℝ] ℝ => F u) h)

#print axioms alternating_coframe_expansion
#print axioms alternating_continuous_on_finite_model
#print axioms exteriorTupleContinuous_apply
#print axioms exteriorTupleContinuous_natural
#print axioms exteriorTupleContinuous_inj

end CannasHarness.HW23
