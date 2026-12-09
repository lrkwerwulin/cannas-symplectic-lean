import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Cannas da Silva, January 2006, §9.4, printed p. 55, note 9,
with the author's correction: nonsingularity is for Id − dfₚ. -/

set_option autoImplicit false

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a finite-dimensional tangent space the corrected fixed-point test
is equivalent to absence of a nonzero vector fixed by the derivative. -/
theorem identitySubDerivative_bijective_iff [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) :
    Function.Bijective (ContinuousLinearMap.id ℝ E - A) ↔
      ∀ v : E, A v = v → v = 0 := by
  let B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A
  change Function.Bijective B ↔ _
  constructor
  · intro h v hv
    apply h.injective
    change v - A v = 0 - A 0
    rw [hv, map_zero, sub_self, sub_zero]
  · intro h
    have hker : LinearMap.ker B.toLinearMap = ⊥ := by
      apply bot_unique
      intro v hv
      have hb : v - A v = 0 := hv
      exact (Submodule.mem_bot ℝ).mpr (h v (sub_eq_zero.mp hb).symm)
    have hi : Function.Injective B.toLinearMap := LinearMap.ker_eq_bot.mp hker
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) rfl).mp hi
    exact ⟨hi, hs⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Nondegeneracy in the corrected footnote: p is fixed, f is differentiable
at p, and its fixed-point linearization has no eigenvector for eigenvalue 1.
Both tangent spaces are modeled on E; the fixed-point condition identifies
the base points. -/
noncomputable def IsNondegenerateSymplecticFixedPoint (f : M → M) (p : M) : Prop :=
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p
  f p = p ∧ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f p ∧
    Function.Bijective (ContinuousLinearMap.id ℝ E - df)

end

#print axioms identitySubDerivative_bijective_iff
#print axioms IsNondegenerateSymplecticFixedPoint

end CannasHarness.Smooth
