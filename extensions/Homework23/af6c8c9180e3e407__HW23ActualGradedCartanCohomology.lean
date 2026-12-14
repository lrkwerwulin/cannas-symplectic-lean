import CannasHarness.HW23OriginalComplexTensorScalar
import Mathlib.LinearAlgebra.Quotient.Basic

/-! HW23 #2, p. 197: the graded complex of the actual freshly verified
original Cartan operator, and its degreewise kernel / previous image,
as complex vector spaces of the original right-polynomial tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
open Polynomial
open scoped Manifold ContDiff TensorProduct CannasHarness.HW23ComplexScalar
namespace CannasHarness.HW23
open HW23ComplexScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

omit [FiniteDimensional ℝ E] in
/-- The identical original real homogeneous subset, closed under the actual
right-polynomial complex scalar action. -/
def actualCartanCochainDegree (n : ℕ) : Submodule ℂ (equivariant IM M) :=
  complexPure (A := invariantForms IM M) (formDegree IM M (invariantForms IM M)) n

omit [FiniteDimensional ℝ E] in
theorem mem_actualCartanCochainDegree_iff (n : ℕ) (t : equivariant IM M) :
    t ∈ actualCartanCochainDegree (E := E) M n ↔ t ∈ totalDegree IM M n := Iff.rfl

/- The following two local canonical instances avoid reducing the nested
subtype towers during quotient class search. -/
local instance (priority := 2500) actualCartanCochainAddGroup (n : ℕ) :
    AddCommGroup (actualCartanCochainDegree (E := E) M n) :=
  @Submodule.addCommGroup ℂ (equivariant IM M) _ _ _
    (actualCartanCochainDegree (E := E) M n)

/-- Reinterpret the same original operator as complex-linear; its actual
ordinary and insertion terms were not replaced. -/
def actualCartanDifferentialComplex (h : ContMDiff IP IM ∞ (circleTime M)) :
    equivariant IM M →ₗ[ℂ] equivariant IM M := by
  let d : invariantForms IM M →ₗ[ℝ] invariantForms IM M := actualCartanOrdinary (E := E) M h
  let c : invariantForms IM M →ₗ[ℝ] invariantForms IM M := actualCartanContraction (E := E) M h
  exact complexCartanLinearization (A := invariantForms IM M) d c

theorem actualCartanDifferentialComplex_apply (h : ContMDiff IP IM ∞ (circleTime M)) (t : equivariant IM M) :
    actualCartanDifferentialComplex (E := E) M h t = actualCartanDifferential (E := E) M h t := rfl

/-- The arrow from degree n to degree n+1 in the actual original complex. -/
def actualCartanDegreeD (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    actualCartanCochainDegree (E := E) M n →ₗ[ℂ] actualCartanCochainDegree (E := E) M (n+1) :=
  LinearMap.codRestrict _ ((actualCartanDifferentialComplex (E := E) M h).domRestrict _)
    (fun v => actualCartanDifferential_degree (E := E) M h v.property)

theorem actualCartanDegreeD_val (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (v : actualCartanCochainDegree (E := E) M n) :
    (actualCartanDegreeD (E := E) M h n v).val = actualCartanDifferential (E := E) M h v.val := rfl

theorem actualCartanDegreeD_zero_zero (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    (actualCartanDegreeD (E := E) M h (n+1)).comp (actualCartanDegreeD (E := E) M h n) = 0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact actualCartanDifferential_square_zero (E := E) M h v.val

def actualCartanCycles (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) : Submodule ℂ (actualCartanCochainDegree (E := E) M n) :=
  LinearMap.ker (actualCartanDegreeD (E := E) M h n)

local instance (priority := 2500) actualCartanCyclesAddGroup
    (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    AddCommGroup (actualCartanCycles (E := E) M h n) :=
  @Submodule.addCommGroup ℂ (actualCartanCochainDegree (E := E) M n) _
    (actualCartanCochainAddGroup (E := E) M n) _
    (actualCartanCycles (E := E) M h n)

theorem mem_actualCartanCycles_iff (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (v : actualCartanCochainDegree (E := E) M n) :
    v ∈ actualCartanCycles (E := E) M h n ↔ actualCartanDifferential (E := E) M h v.val = 0 := by
  apply LinearMap.mem_ker.trans
  constructor
  · intro e
    exact congrArg (fun w : actualCartanCochainDegree (E := E) M (n+1) => w.val) e
  · intro e
    apply Subtype.ext
    exact e

def actualCartanBoundaryIntoCycles (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    actualCartanCochainDegree (E := E) M n →ₗ[ℂ] actualCartanCycles (E := E) M h (n+1) :=
  LinearMap.codRestrict _ (actualCartanDegreeD (E := E) M h n) <| fun v =>
    (mem_actualCartanCycles_iff (E := E) M h (n+1) _).2 <|
      actualCartanDifferential_square_zero (E := E) M h v.val

theorem actualCartanBoundaryIntoCycles_val (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (v : actualCartanCochainDegree (E := E) M n) :
    (actualCartanBoundaryIntoCycles (E := E) M h n v).val.val =
      actualCartanDifferential (E := E) M h v.val := rfl

/-- At degree zero the preceding space is zero, as in the printed sequence. -/
def actualCartanBoundaries (h : ContMDiff IP IM ∞ (circleTime M)) : (n : ℕ) → Submodule ℂ (actualCartanCycles (E := E) M h n)
  | 0 => ⊥
  | n+1 => LinearMap.range (actualCartanBoundaryIntoCycles (E := E) M h n)

abbrev actualCartanCohomology (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :=
  (actualCartanCycles (E := E) M h n) ⧸ actualCartanBoundaries (E := E) M h n

def actualCartanClass (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    actualCartanCycles (E := E) M h n →ₗ[ℂ] actualCartanCohomology (E := E) M h n :=
  (actualCartanBoundaries (E := E) M h n).mkQ

theorem actualCartanClass_surjective (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) :
    Function.Surjective (actualCartanClass (E := E) M h n) :=
  Submodule.mkQ_surjective _

theorem actualCartanClass_zero_degree_zero (h : ContMDiff IP IM ∞ (circleTime M)) (z : actualCartanCycles (E := E) M h 0) :
    actualCartanClass (E := E) M h 0 z = 0 ↔ z = 0 := by
  change Submodule.Quotient.mk z = (0 : actualCartanCohomology (E := E) M h 0) ↔ z = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_bot ℂ

theorem actualCartanClass_eq_iff_actual_boundary (h : ContMDiff IP IM ∞ (circleTime M)) (n : ℕ) (a b : actualCartanCycles (E := E) M h (n+1)) :
    actualCartanClass (E := E) M h (n+1) a = actualCartanClass (E := E) M h (n+1) b ↔
      ∃ v : actualCartanCochainDegree (E := E) M n,
        a.val.val - b.val.val = actualCartanDifferential (E := E) M h v.val := by
  change (Submodule.Quotient.mk a : actualCartanCohomology (E := E) M h (n+1)) =
    Submodule.Quotient.mk b ↔ _
  rw [Submodule.Quotient.eq]
  change a-b ∈ LinearMap.range (actualCartanBoundaryIntoCycles (E := E) M h n) ↔ _
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(congrArg (fun w : actualCartanCycles (E := E) M h (n+1) => w.val.val) hv).symm⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,Subtype.ext <| Subtype.ext hv.symm⟩

#print axioms mem_actualCartanCochainDegree_iff
#print axioms actualCartanDifferentialComplex_apply
#print axioms actualCartanDegreeD_val
#print axioms actualCartanDegreeD_zero_zero
#print axioms mem_actualCartanCycles_iff
#print axioms actualCartanBoundaryIntoCycles_val
#print axioms actualCartanClass_surjective
#print axioms actualCartanClass_zero_degree_zero
#print axioms actualCartanClass_eq_iff_actual_boundary

end CannasHarness.HW23
