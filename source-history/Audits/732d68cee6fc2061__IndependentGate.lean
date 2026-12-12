import CannasHarness.Chapter03ActualSimplyConnectedDeRhamOneVanishing

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamRaw
open Ch03DeRhamOne

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/- Independent literal input formulas: no reference to the new C or B def. -/
private def rawGlobalCycles : Submodule ℝ (Form E M 1) :=
  Submodule.span ℝ {α | Form.IsSmoothOn α (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), Form.exteriorDerivative α p = 0}

private def rawGlobalBoundaries : Submodule ℝ (Form E M 1) :=
  Submodule.span ℝ {α | ∃ β : Form E M 0, Form.IsSmoothOn β (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), α p = Form.exteriorDerivative β p}

private abbrev RawCohomology {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (C B : Submodule R V) : Type _ :=
  @HasQuotient.Quotient ↥C (Submodule R ↥C) Submodule.hasQuotient (B.comap C.subtype)

private abbrev RawQuotient :=
  RawCohomology (rawGlobalCycles E M) (rawGlobalBoundaries E M)

variable {E M} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw_original_global_one_cocycles_are_boundaries
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ) :
    rawGlobalCycles E M = rawGlobalBoundaries E M :=
  actual_global_deRham_one_cocycles_eq_boundaries h

theorem raw_original_literal_global_one_quotient_vanishes
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ) :
    Subsingleton (RawQuotient E M) :=
  actual_global_deRham_one_subsingleton h

theorem raw_original_literal_global_one_arbitrary_class_zero
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ)
    (q : RawQuotient E M) : q = 0 :=
  actual_global_deRham_one_every_class_zero h q

omit [FiniteDimensional ℝ E] in
theorem raw_original_exact_zero_form_has_zero_class
    (b : Form E M 0) (hb : b.IsSmoothOn (univ : Set M)) :
    ∃ h : Form.exteriorDerivative b ∈ rawGlobalCycles E M,
      (Quotient.mk _ ⟨Form.exteriorDerivative b,h⟩ : RawQuotient E M) = (0 : RawQuotient E M) := by
  have hB : Form.exteriorDerivative b ∈ actualGlobalOneBoundaries E M :=
    Submodule.subset_span ⟨b,hb,fun _ _ => rfl⟩
  have hC : Form.exteriorDerivative b ∈ actualGlobalOneCocycles E M :=
    actual_global_one_boundaries_le_cocycles hB
  exact ⟨hC,(actual_global_deRham_one_class_eq_zero_iff ⟨_,hC⟩).mpr hB⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- This is the expanded raw formula, not the unavailable old named constant. -/
theorem raw_original_literal_global_one_quotient_formula_identity :
    RawQuotient E M = ActualGlobalDeRhamOne E M := rfl

#print axioms raw_original_literal_global_one_quotient_formula_identity
#print axioms raw_original_global_one_cocycles_are_boundaries
#print axioms raw_original_literal_global_one_quotient_vanishes
#print axioms raw_original_literal_global_one_arbitrary_class_zero
#print axioms raw_original_exact_zero_form_has_zero_class
end CannasHarness.Smooth.Ch03DeRhamRaw
