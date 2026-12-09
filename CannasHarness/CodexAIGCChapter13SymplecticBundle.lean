import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! # Symplectic vector bundles
Cannas da Silva, physical PDF 82:b007, second bullet. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Bundle
open Bundle Set
namespace CannasHarness.Smooth.Ch13Bundle

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]

abbrev FiberForm := ∀ x : M, B x [⋀^Fin 2]→L[ℝ] ℝ
abbrev FiberComplexOperator := ∀ x : M, B x →L[ℝ] B x

/-- Coefficients obtained by the actual inverse linear trivialization of
the given vector bundle. -/
def formInTrivialization (omega : FiberForm B) (a : M) (x : M) : F [⋀^Fin 2]→L[ℝ] ℝ :=
  (omega x).compContinuousLinearMap ((trivializationAt F B a).symmL ℝ x)

/-- The printed field of smooth, fiberwise nondegenerate skew pairings, on
an arbitrary real smooth vector bundle rather than only the tangent bundle. -/
structure SymplecticVectorBundle [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] where
  form : FiberForm B
  smooth : ∀ a : M,
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (formInTrivialization (F := F) B form a) (trivializationAt F B a).baseSet
  nondegenerate : ∀ (p : M) (u : B p), (∀ v : B p, form p ![u,v] = 0) → u = 0

/-- Local model coefficients of the actual bundle endomorphism. -/
def operatorInTrivialization (J : FiberComplexOperator B) (a : M) (x : M) : F →L[ℝ] F :=
  let e := trivializationAt F B a
  (e.continuousLinearMapAt ℝ x).comp ((J x).comp (e.symmL ℝ x))

/-- A smooth bundle complex structure, specified as multiplication by i
on the original real fibers. -/
structure BundleComplexStructure [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] where
  operator : FiberComplexOperator B
  smooth : ∀ a : M,
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F →L[ℝ] F) ∞
      (operatorInTrivialization (F := F) B operator a) (trivializationAt F B a).baseSet
  square : ∀ p : M, (operator p).comp (operator p) = -ContinuousLinearMap.id ℝ (B p)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

/-- Compatibility is imposed on the same underlying fibers. -/
def Compatible (omega : SymplecticVectorBundle (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) : Prop :=
  (∀ (p : M) (u v : B p), omega.form p ![J.operator p u,J.operator p v] = omega.form p ![u,v]) ∧
  ∀ (p : M) (u : B p), u ≠ 0 → 0 < omega.form p ![u,J.operator p u]

/-- The bundle analogue of the preceding compatibility construction.
The underlying smooth real vector bundle is fixed in both directions.
This is a checked statement, not a proof of the polar construction. -/
def bundleCompatibleStructuresStatement [T2Space M] [SecondCountableTopology M] : Prop :=
  (∀ omega : SymplecticVectorBundle (E := E) (F := F) B,
    ∃ J : BundleComplexStructure (E := E) (F := F) B, Compatible B omega J) ∧
  (∀ J : BundleComplexStructure (E := E) (F := F) B,
    ∃ omega : SymplecticVectorBundle (E := E) (F := F) B, Compatible B omega J)


/-- An actual linear frame whose transition maps to and from the existing
bundle atlas are smooth. The frame need not be a member of the original,
possibly nonsaturated, atlas. -/
structure SmoothBundleFrame where
  chart : Trivialization F (π F B)
  linear : chart.IsLinear ℝ
  toAtlas : letI := linear
    ∀ a : M, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F →L[ℝ] F) ∞
      (fun x ↦ (chart.coordChangeL ℝ (trivializationAt F B a) x : F →L[ℝ] F))
      (chart.baseSet ∩ (trivializationAt F B a).baseSet)
  fromAtlas : letI := linear
    ∀ a : M, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F →L[ℝ] F) ∞
      (fun x ↦ ((trivializationAt F B a).coordChangeL ℝ chart x : F →L[ℝ] F))
      ((trivializationAt F B a).baseSet ∩ chart.baseSet)

/-- The fixed-model symplectic group condition on actual smooth bundle
transition operators. It witnesses reduction of the structure group. -/
def HasSymplecticFrameAtlas (std : F [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∃ frames : M → SmoothBundleFrame (E := E) (F := F) B,
    (∀ a : M, a ∈ (frames a).chart.baseSet) ∧
    ∀ a b : M,
      letI := (frames a).linear
      letI := (frames b).linear
      ∀ x ∈ (frames a).chart.baseSet ∩ (frames b).chart.baseSet,
        std.compContinuousLinearMap ((frames a).chart.coordChangeL ℝ (frames b).chart x :
          F →L[ℝ] F) = std

/-- The structure-group reduction characterization in the same source bullet.
Both sides refer to the actual same smooth real vector bundle. -/
def bundleSymplecticReductionStatement : Prop :=
  Nonempty (SymplecticVectorBundle (E := E) (F := F) B) ↔
    ∃ std : F [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0) ∧
      HasSymplecticFrameAtlas (E := E) B std

#print axioms formInTrivialization
#print axioms SymplecticVectorBundle
#print axioms operatorInTrivialization
#print axioms BundleComplexStructure
#print axioms Compatible
#print axioms bundleCompatibleStructuresStatement
#print axioms SmoothBundleFrame
#print axioms HasSymplecticFrameAtlas
#print axioms bundleSymplecticReductionStatement
end CannasHarness.Smooth.Ch13Bundle
