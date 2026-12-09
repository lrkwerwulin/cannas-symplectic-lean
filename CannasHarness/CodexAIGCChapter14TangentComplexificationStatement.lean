import CannasHarness.CodexAIGCAlmostComplex
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Smooth.Ch14TangentComplexification

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

abbrev RealTangent (p : M) := TangentSpace 𝓘(ℝ,E) p

/-- The actual complex scalar extension of the native real tangent fiber.
Complex scalars are written in the left factor. -/
abbrev ComplexTangent (p : M) := ℂ ⊗[ℝ] RealTangent (E := E) p

def extendedJ (J : AlmostComplexStructure E M) (p : M) :
    ComplexTangent (E := E) p →ₗ[ℂ] ComplexTangent (E := E) p :=
  (J.endomorphism p).toLinearMap.baseChange ℂ

theorem extendedJ_tmul (J : AlmostComplexStructure E M) (p : M)
    (c : ℂ) (v : RealTangent (E := E) p) :
    extendedJ J p (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] J.endomorphism p v :=
  LinearMap.baseChange_tmul (J.endomorphism p).toLinearMap c v

def holomorphicTangent (J : AlmostComplexStructure E M) (p : M) :
    Submodule ℂ (ComplexTangent (E := E) p) :=
  Module.End.eigenspace (extendedJ J p) Complex.I

def antiHolomorphicTangent (J : AlmostComplexStructure E M) (p : M) :
    Submodule ℂ (ComplexTangent (E := E) p) :=
  Module.End.eigenspace (extendedJ J p) (-Complex.I)

def holomorphicProjection (J : AlmostComplexStructure E M) (p : M) :
    ComplexTangent (E := E) p →ₗ[ℂ] ComplexTangent (E := E) p :=
  (1/2 : ℂ) • (LinearMap.id - Complex.I • extendedJ J p)

def antiHolomorphicProjection (J : AlmostComplexStructure E M) (p : M) :
    ComplexTangent (E := E) p →ₗ[ℂ] ComplexTangent (E := E) p :=
  (1/2 : ℂ) • (LinearMap.id + Complex.I • extendedJ J p)

/-- Lecture 14 §14.1, PDF p86 b010–018: the genuine spectral splitting
on each tangent fiber, with the specified projections and both real-linear
identifications (the second is complex-antilinear relative to J).
This does not assert the additional smooth vector-bundle packaging. -/
def tangentComplexificationFiberSplitStatement (J : AlmostComplexStructure E M) : Prop :=
  ∀ p : M,
    (∃ e : ComplexTangent (E := E) p ≃ₗ[ℂ]
        (holomorphicTangent J p × antiHolomorphicTangent J p),
      ∀ z : ComplexTangent (E := E) p,
        ((e z).1 : ComplexTangent (E := E) p) = holomorphicProjection J p z ∧
        ((e z).2 : ComplexTangent (E := E) p) = antiHolomorphicProjection J p z) ∧
    (∃ ep : RealTangent (E := E) p ≃ₗ[ℝ] holomorphicTangent J p,
      (∀ v : RealTangent (E := E) p,
        (ep v : ComplexTangent (E := E) p) =
          (1/2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] J.endomorphism p v)) ∧
      ∀ v : RealTangent (E := E) p, ep (J.endomorphism p v) = Complex.I • ep v) ∧
    (∃ en : RealTangent (E := E) p ≃ₗ[ℝ] antiHolomorphicTangent J p,
      (∀ v : RealTangent (E := E) p,
        (en v : ComplexTangent (E := E) p) =
          (1/2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v + Complex.I ⊗ₜ[ℝ] J.endomorphism p v)) ∧
      ∀ v : RealTangent (E := E) p, en (J.endomorphism p v) = -Complex.I • en v)

#print axioms extendedJ_tmul
#print axioms tangentComplexificationFiberSplitStatement
end CannasHarness.Smooth.Ch14TangentComplexification

