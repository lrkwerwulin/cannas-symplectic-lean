import CannasHarness.HW23ContinuousExteriorTuple
import CannasHarness.HW23LocalOneNaturality

/-! Finite-dimensional fibrewise factorization of the same homogeneous
cotangent exterior elements. Only the linear quotient and its actual
annihilated kernel are used, with no selected global horizontal bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
noncomputable section
open Set Function ExteriorAlgebra
namespace CannasHarness.HW23

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hw23ExteriorTuple_constant_of_lift
    {n : ℕ} (d : E →ₗ[ℝ] F) (β : E [⋀^Fin n]→ₗ[ℝ] ℝ)
    (hβ : ∀ (v : Fin n → E) (i : Fin n), d (v i) = 0 → β v = 0)
    (u v : Fin n → E) (he : ∀ i, d (u i) = d (v i)) : β u = β v := by
  let m (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then v j else u j
  have hm (s : Finset (Fin n)) : β (m s) = β u := by
    induction s using Finset.induction_on with
    | empty => simp [m]
    | @insert i s hi ih =>
      have h1 : m (insert i s) = Function.update (m s) i (v i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [m]
        · simp [m,hj]
      have h2 : d (Function.update (m s) i (v i - m s i) i) = 0 := by
        rw [Function.update_self,map_sub]; simp [m,hi,he i]
      have hz := hβ (Function.update (m s) i (v i - m s i)) i h2
      rw [β.map_update_sub,Function.update_eq_self] at hz
      exact (congrArg β h1).trans ((sub_eq_zero.mp hz).trans ih)
  have hv : m Finset.univ = v := by funext j; simp [m]
  rw [←hv,hm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hw23ExteriorTuple_annihilates_span
    {n : ℕ} {X : E} {a : EA (Module.Dual ℝ E)}
    (ha : ∀ (u : Fin n → E) (i : Fin n), u i = X → evaluateExteriorTuple n u a = 0)
    {u : Fin n → E} {i : Fin n} (h : u i ∈ ℝ ∙ X) :
    evaluateExteriorTuple n u a = 0 := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
  let A := exteriorTupleAlternating n a
  change A u = 0
  have hu : u = Function.update u i (r • X) := by
    rw [hr,Function.update_eq_self]
  rw [hu,A.map_update_smul]
  have hA : A (Function.update u i X) = 0 := ha _ _ (Function.update_self i X u)
  rw [hA,smul_zero]

omit [FiniteDimensional ℝ E] in
theorem hw23ExteriorFibrePull_injective
    {n : ℕ} (d : E →ₗ[ℝ] F) (hd : Surjective d) {a b : EA (Module.Dual ℝ F)}
    (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ F)) (hb : b ∈ ⋀[ℝ]^n (Module.Dual ℝ F))
    (h : ExteriorAlgebra.map d.dualMap a = ExteriorAlgebra.map d.dualMap b) : a = b := by
  apply evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution ha hb
  intro v
  choose u hu using fun i => hd (v i)
  have hv : d ∘ u = v := funext hu
  have he := congrArg (evaluateExteriorTuple n u) h
  simpa only [evaluateExteriorTuple_natural,hv] using he

omit [FiniteDimensional ℝ F] in
theorem hw23ExteriorFibreFactor
    {n : ℕ} (d : E →ₗ[ℝ] F) (r : F →ₗ[ℝ] E) (hr : ∀ x, d (r x) = x)
    (a : EA (Module.Dual ℝ E)) (ha : a ∈ ⋀[ℝ]^n (Module.Dual ℝ E))
    (h : ∀ (u : Fin n → E) (i : Fin n), d (u i) = 0 → evaluateExteriorTuple n u a = 0) :
    ExteriorAlgebra.map d.dualMap (ExteriorAlgebra.map r.dualMap a) = a := by
  apply evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution
    (exteriorMap_homogeneous _ (exteriorMap_homogeneous _ ha)) ha
  intro u
  rw [evaluateExteriorTuple_natural,evaluateExteriorTuple_natural]
  exact hw23ExteriorTuple_constant_of_lift d (exteriorTupleAlternating n a) h _ _
    (fun i => hr (d (u i)))

#print axioms hw23ExteriorTuple_constant_of_lift
#print axioms hw23ExteriorTuple_annihilates_span
#print axioms hw23ExteriorFibrePull_injective
#print axioms hw23ExteriorFibreFactor

end CannasHarness.HW23
