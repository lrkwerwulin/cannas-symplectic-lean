import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Cotangent forms

Cannas da Silva §§2.2–2.4. The cotangent space is the continuous dual of
the tangent space. We use the total space of mathlib's smooth Hom bundle
from the tangent bundle to the trivial real line bundle.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

abbrev CotangentFiber (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : M) :=
  TangentSpace 𝓘(ℝ, E) p →L[ℝ] Bundle.Trivial M ℝ p

abbrev CotangentBundle (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ) (CotangentFiber E M)

abbrev CotangentModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (E →L[ℝ] ℝ)

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

instance cotangentCharts : ChartedSpace (CotangentModel E) (CotangentBundle E M) := by
  change ChartedSpace (ModelProd E (E →L[ℝ] ℝ)) (CotangentBundle E M)
  infer_instance

/-- The tautological form α at (x, ξ) is `ξ ∘ dπ`. -/
def tautologicalForm : Form (CotangentModel E) (CotangentBundle E M) 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (CotangentModel E) ℝ (0 : Fin 1)
    (p.snd.comp (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E)
      (fun q : CotangentBundle E M ↦ q.proj) p))

/-- The canonical two-form `-dα` of the source. -/
def canonicalCotangentForm : Form (CotangentModel E) (CotangentBundle E M) 2 :=
  -Form.exteriorDerivative (tautologicalForm (E := E) (M := M))

/-- The cotangent lift sends `(x, ξ)` to `(f x, ξ ∘ d(f⁻¹))`. -/
def cotangentLift (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    CotangentBundle E M → CotangentBundle F N :=
  fun p ↦ ⟨f p.proj, p.snd.comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f.symm (f p.proj))⟩

/-- Proposition 2.1. -/
def cotangentLiftPreservesTautologicalStatement (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : Prop :=
  Form.pullback (cotangentLift f) (tautologicalForm (E := F) (M := N)) =
    tautologicalForm (E := E) (M := M)

/-- Corollary 2.2, stated as preservation of the canonical two-form. -/
def cotangentLiftPreservesCanonicalStatement (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : Prop :=
  Form.pullback (cotangentLift f) (canonicalCotangentForm (E := F) (M := N)) =
    canonicalCotangentForm (E := E) (M := M)

end CannasHarness.Smooth
