import CannasHarness.Chapter06DeRhamPullback
import CannasHarness.Chapter06CohomologyQuotientMap
import CannasHarness.Chapter07OriginalRelativePrimitive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09H1ActualPrimitive
open Ch06DeRhamPullback Ch06CohomologyQuotientMap Ch07OriginalRelativePrimitive
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]

/-- The archived SPAN of exact forms consists of single ACTUAL smooth
primitives, not just an unexamined span-membership or cohomology witness. -/
theorem boundary_has_actual_primitive (k : ℕ) (A : Form E N (k+1))
    (hA : A ∈ deRhamBoundaries E N univ (k+1)) :
    ∃ B : Form E N k, Form.IsSmoothOn B univ ∧ A = B.exteriorDerivative := by
  refine Submodule.span_induction (p := fun A _ =>
    ∃ B : Form E N k, Form.IsSmoothOn B univ ∧ A = B.exteriorDerivative) ?_ ?_ ?_ ?_ hA
  · rintro A ⟨B,hB,hAB⟩
    exact ⟨B,hB,funext fun p => hAB p (mem_univ p)⟩
  · refine ⟨0,smoothOn_zero univ,?_⟩
    funext p
    exact (exterior_zero p).symm
  · rintro A C _ _ ⟨B,hB,rfl⟩ ⟨D,hD,rfl⟩
    refine ⟨B+D,smoothOn_add B D hB hD,?_⟩
    funext p
    exact (exterior_add B D isOpen_univ hB hD p (mem_univ p)).symm
  · rintro r A _ ⟨B,hB,rfl⟩
    refine ⟨r•B,smoothOn_smul r B hB,?_⟩
    funext p
    exact (exterior_smul r B p).symm

/-- ACTUAL first de Rham quotient vanishing yields a single genuine smooth
zero-form whose native exterior derivative is the given original closed
one-form. No primitive, inverse map, boundary generator or exactness equation
is given: the quotient equality and span reconstruction are both proved. -/
theorem h1_zero_actual_primitive
    (hH : Subsingleton (DeRhamCohomology E N univ 1))
    (μ : Form E N 1) (hμ : μ.IsSmooth) (hClosed : μ.IsClosed) :
    ∃ B : Form E N 0, B.IsSmooth ∧ B.exteriorDerivative = μ := by
  let C := deRhamCocycles E N univ 1
  let D := deRhamBoundaries E N univ 1
  have hC : μ ∈ C := Submodule.subset_span
    ⟨globally_smooth_locally μ hμ univ,fun p _ => globally_closed_exterior μ hClosed p⟩
  let a : C := ⟨μ,hC⟩
  have hQ : (Submodule.Quotient.mk a : cohomologyQuotient C D) = Submodule.Quotient.mk (0:C) :=
    hH.elim _ _
  have hD := (class_eq_iff C D a 0).mp hQ
  change μ-0 ∈ D at hD
  rw [sub_zero] at hD
  obtain ⟨B,hB,hBμ⟩ := boundary_has_actual_primitive 0 μ hD
  refine ⟨B,?_,hBμ.symm⟩
  simpa only [Form.IsSmoothOn,Form.IsSmooth,preimage_univ,inter_univ] using hB

#print axioms boundary_has_actual_primitive
#print axioms h1_zero_actual_primitive
end CannasHarness.Smooth.Ch09H1ActualPrimitive
