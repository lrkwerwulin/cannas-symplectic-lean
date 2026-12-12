import CannasHarness.CodexAIGCCohomology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
noncomputable section
namespace CannasHarness.Smooth.Ch06CohomologyQuotientMap
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A specified cycle map descends through the actual boundary relation.
There is no choice of an inverse or vector-space equivalence here. -/
def induced (C₁ B₁ : Submodule ℝ V) (C₂ B₂ : Submodule ℝ W)
    (P : C₁ →ₗ[ℝ] C₂) (h : ∀ a : C₁, a.1∈B₁ → (P a).1∈B₂) :
    cohomologyQuotient C₁ B₁ →ₗ[ℝ] cohomologyQuotient C₂ B₂ :=
  Submodule.mapQ (B₁.comap C₁.subtype) (B₂.comap C₂.subtype) P (by
    intro a ha
    exact h a ha)

theorem induced_mk (C₁ B₁ : Submodule ℝ V) (C₂ B₂ : Submodule ℝ W)
    (P : C₁ →ₗ[ℝ] C₂) (h : ∀ a : C₁, a.1∈B₁ → (P a).1∈B₂) (a : C₁) :
    induced C₁ B₁ C₂ B₂ P h (Submodule.Quotient.mk a)=Submodule.Quotient.mk (P a) := rfl

/-- Equality of classes is exactly the actual boundary relation, not
an arbitrary equivalence of the quotient sets. -/
theorem class_eq_iff (C B : Submodule ℝ V) (a b : C) :
    (Submodule.Quotient.mk a : cohomologyQuotient C B)=Submodule.Quotient.mk b ↔
      a.1-b.1∈B :=
  Submodule.Quotient.eq (B.comap C.subtype)

#print axioms class_eq_iff
#print axioms induced
#print axioms induced_mk
end CannasHarness.Smooth.Ch06CohomologyQuotientMap
