import CannasHarness.Chapter21ActualLeftInvariantEvaluation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch21Left

namespace RawCannasLeftEvaluation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ,E) ∞ G]
local notation "J" => 𝓘(ℝ,E)

/-- A subspace of actual sections, cut out by smoothness and the literal
push-forward identity, on which evaluation is the desired isomorphism. -/
theorem raw_real_lie_group_evaluation :
    ∃ S : Submodule ℝ ((x : G) → TangentSpace J x),
      (∀ X, X ∈ S ↔
        ContMDiff J (J).tangent ∞ (fun x => (X x : TangentBundle J G)) ∧
        ∀ a x : G, mfderiv J J (fun y => a * y) x (X x) = X (a * x)) ∧
      ∃ e : S ≃ₗ[ℝ] TangentSpace J (1 : G),
        (∀ X, e X = X.val 1) ∧
        (∀ v a, (e.symm v).val a = mfderiv J J (fun y => a * y) 1 v) :=
  ⟨leftFields G J, left_fields_iff J, actual_left_invariant_eval J⟩

theorem raw_unique_left_invariant_extension (v : TangentSpace J (1 : G)) :
    ∃! X : (x : G) → TangentSpace J x,
      X 1 = v ∧ ContMDiff J (J).tangent ∞ (fun x => (X x : TangentBundle J G)) ∧
      ∀ a x : G, mfderiv J J (a * ·) x (X x) = X (a * x) := by
  obtain ⟨S, hS, e, he, _⟩ := raw_real_lie_group_evaluation (E := E) (G := G)
  refine ⟨(e.symm v).val, ⟨(he _).symm.trans (e.apply_symm_apply v),
    (hS _).mp (e.symm v).property⟩, ?_⟩
  intro X hX
  let Y : S := ⟨X, (hS _).mpr hX.2⟩
  have hy : e Y = e (e.symm v) := (he Y).trans (hX.1.trans (e.apply_symm_apply v).symm)
  exact congrArg Subtype.val (e.injective hy)

#print axioms raw_real_lie_group_evaluation
#print axioms raw_unique_left_invariant_extension
end RawCannasLeftEvaluation
