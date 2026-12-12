import CannasHarness.Chapter03NativeZeroFormExactDifferential
import CannasHarness.CodexAIGCContact
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The literal global degree-one cycles/exact-forms quotient of the original
native forms. The old univ/1 generator formulas are written literally,
but the legacy omnibus module is not imported or identified by a Lean alias. -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamOne

section QuotientAlgebra
variable {R V} [Ring R] [AddCommGroup V] [Module R V]

/-- As in the original convention, intersect boundaries with cycles by comap. -/
abbrev actualNativeCohomologyQuotient (C B : Submodule R V) : Type _ :=
  @HasQuotient.Quotient ↥C (Submodule R ↥C) Submodule.hasQuotient (B.comap C.subtype)

def actualNativeCohomologyClass (C B : Submodule R V) (x : C) : actualNativeCohomologyQuotient C B :=
  Quotient.mk _ x

theorem actual_native_cohomology_class_eq_zero_iff
    (C B : Submodule R V) (x : C) :
    actualNativeCohomologyClass C B x = 0 ↔ (x : V) ∈ B :=
  Submodule.Quotient.mk_eq_zero (B.comap C.subtype)

theorem actual_native_cohomology_subsingleton_of_le
    (C B : Submodule R V) (h : C ≤ B) : Subsingleton (actualNativeCohomologyQuotient C B) := by
  apply (Submodule.Quotient.subsingleton_iff).mpr
  exact top_unique (fun (x : C) _ => h x.prop)
end QuotientAlgebra

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def actualGlobalOneCocycles : Submodule ℝ (Form E M 1) :=
  Submodule.span ℝ {α | α.IsSmoothOn (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), Form.exteriorDerivative α p = 0}

def actualGlobalOneBoundaries : Submodule ℝ (Form E M 1) :=
  Submodule.span ℝ {α | ∃ β : Form E M 0, β.IsSmoothOn (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), α p = Form.exteriorDerivative β p}

abbrev ActualGlobalDeRhamOne :=
  actualNativeCohomologyQuotient (actualGlobalOneCocycles E M) (actualGlobalOneBoundaries E M)

def actualGlobalDeRhamOneClass (α : actualGlobalOneCocycles E M) : ActualGlobalDeRhamOne E M :=
  actualNativeCohomologyClass (actualGlobalOneCocycles E M) (actualGlobalOneBoundaries E M) α

variable {E M}

theorem native_form_isSmoothOn_univ_iff {k : ℕ} (α : Form E M k) :
    α.IsSmoothOn (univ : Set M) ↔ α.IsSmooth := by
  simp only [Form.IsSmoothOn, Form.IsSmooth, preimage_univ, inter_univ]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The raw legacy-compatible generator condition is native chart closedness
for an actual smooth form; the converse uses genuine chart naturality. -/
theorem actual_native_closed_iff_pointwise_exterior_zero (α : Form E M 1)
    (hα : α.IsSmooth) : α.IsClosed ↔ ∀ p, Form.exteriorDerivative α p = 0 := by
  constructor
  · intro h p
    exact congrFun (Ch18ActualFlowPreservation.actual_native_closed_form_exterior_zero α h) p
  · intro h p y hy
    rw [← Ch16LocalExteriorCalculus.exteriorDerivative_inChart α hα p y hy]
    change (Form.exteriorDerivative α ((chartAt E p).symm y)).compContinuousLinearMap _ = 0
    rw [h ((chartAt E p).symm y)]
    ext v
    rfl

omit [FiniteDimensional ℝ E] in
/-- Actual exterior derivatives are smooth closed cycles, not formal labels. -/
theorem actual_global_one_boundaries_le_cocycles :
    actualGlobalOneBoundaries E M ≤ actualGlobalOneCocycles E M := by
  apply Submodule.span_le.mpr
  rintro α ⟨β,hβ,hαβ⟩
  have he : α = Form.exteriorDerivative β := funext (fun p => hαβ p (mem_univ p))
  rw [he]
  apply Submodule.subset_span
  have hB := (native_form_isSmoothOn_univ_iff β).mp hβ
  have hS := Ch16LocalExteriorCalculus.exteriorDerivative_isSmooth β hB
  have hC := Ch16LocalExteriorCalculus.exteriorDerivative_isClosed β hB
  exact ⟨(native_form_isSmoothOn_univ_iff _).mpr hS,
    fun p _ => (actual_native_closed_iff_pointwise_exterior_zero _ hS).mp hC p⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem actual_global_deRham_one_class_eq_zero_iff
    (α : actualGlobalOneCocycles E M) :
    actualGlobalDeRhamOneClass E M α = 0 ↔ (α : Form E M 1) ∈ actualGlobalOneBoundaries E M :=
  actual_native_cohomology_class_eq_zero_iff (actualGlobalOneCocycles E M) (actualGlobalOneBoundaries E M) α

#print axioms actual_native_cohomology_class_eq_zero_iff
#print axioms actual_native_cohomology_subsingleton_of_le
#print axioms native_form_isSmoothOn_univ_iff
#print axioms actual_native_closed_iff_pointwise_exterior_zero
#print axioms actual_global_one_boundaries_le_cocycles
#print axioms actual_global_deRham_one_class_eq_zero_iff
end CannasHarness.Smooth.Ch03DeRhamOne
