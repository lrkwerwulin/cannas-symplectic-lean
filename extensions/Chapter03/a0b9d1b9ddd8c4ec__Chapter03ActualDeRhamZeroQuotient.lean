import CannasHarness.Chapter03ActualClosedZeroFormsLocallyConstant

/-! Literal legacy global degree-zero quotient. This uses its actual univ/0
boundary convention, i.e. forms whose restriction is zero, and checks that
in the global case that submodule is bottom. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamZero
open Ch03DeRhamOne

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def actualGlobalZeroCocycles : Submodule ℝ (Form E M 0) :=
  Submodule.span ℝ {α | α.IsSmoothOn (univ : Set M) ∧
    ∀ p ∈ (univ : Set M), Form.exteriorDerivative α p = 0}

def actualGlobalZeroBoundaries : Submodule ℝ (Form E M 0) :=
  Submodule.span ℝ {α | ∀ p ∈ (univ : Set M), α p = 0}

abbrev ActualGlobalDeRhamZero :=
  actualNativeCohomologyQuotient (actualGlobalZeroCocycles E M) (actualGlobalZeroBoundaries E M)

def actualGlobalDeRhamZeroClass (a : actualGlobalZeroCocycles E M) : ActualGlobalDeRhamZero E M :=
  actualNativeCohomologyClass (actualGlobalZeroCocycles E M) (actualGlobalZeroBoundaries E M) a

private def locallyConstantZeroForms : Submodule ℝ (Form E M 0) where
  carrier := {a | IsLocallyConstant (nativeZeroFormValue a)}
  zero_mem' := IsLocallyConstant.const (0:ℝ)
  add_mem' := fun hA hB => IsLocallyConstant.add hA hB
  smul_mem' c {A} hA := (show IsLocallyConstant (nativeZeroFormValue A) from hA).comp (fun t : ℝ => c • t)

theorem actual_global_zero_boundaries_eq_bot :
    actualGlobalZeroBoundaries E M = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  intro A hA
  exact (Submodule.mem_bot ℝ).mpr (funext (fun p => hA p (mem_univ p)))

variable {E M}

theorem actual_global_zero_cocycle_iff_locally_constant [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : Form E M 0) : A ∈ actualGlobalZeroCocycles E M ↔ IsLocallyConstant (nativeZeroFormValue A) := by
  constructor
  · have hle : actualGlobalZeroCocycles E M ≤ locallyConstantZeroForms E M := by
      apply Submodule.span_le.mpr
      intro a ha
      exact (actual_native_closed_zero_form_iff_locally_constant a).mp ha
    exact fun h => hle h
  · intro h
    exact Submodule.subset_span ((actual_native_closed_zero_form_iff_locally_constant A).mpr h)

section Algebra
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

private theorem boundary_comap_eq_bot (C B : Submodule R V) (hB : B = ⊥) :
    B.comap C.subtype = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have he : (x : V) = 0 := (Submodule.mem_bot R).mp (hB ▸ (show (x : V) ∈ B from hx))
  exact (Submodule.mem_bot R).mpr (Subtype.ext he)

def actualNativeCohomologyEquivCyclesOfBot (C B : Submodule R V) (hB : B = ⊥) :
    actualNativeCohomologyQuotient C B ≃ₗ[R] C :=
  (B.comap C.subtype).quotEquivOfEqBot (boundary_comap_eq_bot C B hB)

@[simp] theorem actual_native_cohomology_equiv_cycles_of_bot_class
    (C B : Submodule R V) (hB : B = ⊥) (a : C) :
    actualNativeCohomologyEquivCyclesOfBot C B hB (actualNativeCohomologyClass C B a) = a := rfl

@[simp] theorem actual_native_cohomology_equiv_cycles_of_bot_symm
    (C B : Submodule R V) (hB : B = ⊥) (a : C) :
    (actualNativeCohomologyEquivCyclesOfBot C B hB).symm a = actualNativeCohomologyClass C B a := rfl
end Algebra

def actualGlobalDeRhamZeroEquivCycles :
    ActualGlobalDeRhamZero E M ≃ₗ[ℝ] actualGlobalZeroCocycles E M :=
  actualNativeCohomologyEquivCyclesOfBot _ _ (actual_global_zero_boundaries_eq_bot E M)

#print axioms actual_global_zero_boundaries_eq_bot
#print axioms actual_global_zero_cocycle_iff_locally_constant
#print axioms actual_native_cohomology_equiv_cycles_of_bot_class
#print axioms actual_native_cohomology_equiv_cycles_of_bot_symm
end CannasHarness.Smooth.Ch03DeRhamZero
