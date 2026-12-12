import CannasHarness.Chapter03ActualDeRhamZeroConnectedComponents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamZeroRaw
open Ch03DeRhamZero Ch03DeRhamOne

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private def rawCycles : Submodule ℝ (Form E M 0) :=
  Submodule.span ℝ {α | Form.IsSmoothOn α (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), Form.exteriorDerivative α p = 0}

private def rawBoundaries : Submodule ℝ (Form E M 0) :=
  Submodule.span ℝ {α | ∀ p ∈ (univ : Set M), α p = 0}

private abbrev RawCohomology {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (C B : Submodule R V) : Type _ :=
  @HasQuotient.Quotient ↥C (Submodule R ↥C) Submodule.hasQuotient (B.comap C.subtype)

private abbrev RawZero :=
  RawCohomology (rawCycles E M) (rawBoundaries E M)

theorem raw_literal_legacy_global_zero_formula_identity :
    RawZero E M = ActualGlobalDeRhamZero E M := rfl

variable {E M} [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_native_closed_zero_form_iff_local_constancy
    (a : Form E M 0) :
    (Form.IsSmoothOn a (univ : Set M) ∧ ∀ p ∈ (univ : Set M), Form.exteriorDerivative a p = 0) ↔
      IsLocallyConstant (fun p => a p ![]) :=
  actual_native_closed_zero_form_iff_locally_constant a

def raw_global_zero_equiv_actual_components :
    RawZero E M ≃ₗ[ℝ] (ConnectedComponents M → ℝ) :=
  actualGlobalDeRhamZeroEquivComponents

theorem raw_global_zero_ev_at_component (a : rawCycles E M) (x : M) :
    raw_global_zero_equiv_actual_components (Quotient.mk _ a) (ConnectedComponents.mk x) =
      a.val x ![] :=
  actual_global_deRham_zero_equiv_components_apply a x

theorem raw_every_component_function_has_native_closed_zero_form
    (f : ConnectedComponents M → ℝ) :
    ∃ a : rawCycles E M, (raw_global_zero_equiv_actual_components (E:=E)).symm f =
      (Quotient.mk _ a : RawZero E M) ∧ ∀ p : M, a.val p ![] = f (ConnectedComponents.mk p) := by
  refine ⟨actualZeroCocycleFromComponentValues f,actual_global_deRham_zero_equiv_components_symm f,?_⟩
  intro p
  rfl

theorem raw_distinct_components_separated_by_one_closed_zero_form
    (x y : M) (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∃ a : rawCycles E M, a.val x ![] = 0 ∧ a.val y ![] = 1 := by
  classical
  let f : ConnectedComponents M → ℝ := fun c => if c = ConnectedComponents.mk y then 1 else 0
  obtain ⟨a,_,hVal⟩ := raw_every_component_function_has_native_closed_zero_form (E:=E) f
  exact ⟨a,(hVal x).trans (if_neg h),(hVal y).trans (if_pos rfl)⟩

theorem raw_connected_global_zero_actual_real_evaluation [ConnectedSpace M]
    (a : rawCycles E M) (x : M) :
    ∃ e : RawZero E M ≃ₗ[ℝ] ℝ, e (Quotient.mk _ a) = a.val x ![] :=
  ⟨actualGlobalDeRhamZeroEquivReal x,actual_global_deRham_zero_connected_evaluation a x⟩

#print axioms raw_literal_legacy_global_zero_formula_identity
#print axioms raw_native_closed_zero_form_iff_local_constancy
#print axioms raw_global_zero_ev_at_component
#print axioms raw_every_component_function_has_native_closed_zero_form
#print axioms raw_distinct_components_separated_by_one_closed_zero_form
#print axioms raw_connected_global_zero_actual_real_evaluation
end CannasHarness.Smooth.Ch03DeRhamZeroRaw
