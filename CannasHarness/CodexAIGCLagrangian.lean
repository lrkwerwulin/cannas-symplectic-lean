import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCSelectedStatements

/-!
# Lagrangian submanifolds of cotangent bundles and products

Cannas da Silva, §§3.2–3.4. The conormal subset is specified by
annihilating the actual tangent image, inside the globally defined
cotangent bundle. The product carries the twisted form of the source.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- A covector field regarded as a section of the cotangent bundle. -/
def cotangentSection (μ : Form E M 1) (p : M) : CotangentBundle E M :=
  ⟨p, (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (μ p)⟩

/-- Proposition 3.4. -/
def sectionPullbackTautologicalStatement (μ : Form E M 1) : Prop :=
  Form.IsSmooth μ →
    Form.pullback (E := E) (cotangentSection μ)
      (tautologicalForm (E := E) (M := M)) = μ

/-- The conormal bundle viewed as a subset of the ambient cotangent bundle. -/
def conormalBundleSet (S : ClosedSubmanifold F N E M) : Set (CotangentBundle E M) :=
  {z | ∃ p : N, z.proj = S.inclusion p ∧
    ∀ v : TangentSpace 𝓘(ℝ, F) p,
      z.snd (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p v) = 0}

/-- Proposition 3.6, with the conormal bundle supplied with its smooth
submanifold structure and with the literal inclusion as the map. -/
def tautologicalVanishesOnConormalStatement (S : ClosedSubmanifold F N E M) : Prop :=
  let Z := ↥(conormalBundleSet S)
  ∀ (charts : ChartedSpace E Z),
    letI : ChartedSpace E Z := charts
    IsManifold 𝓘(ℝ, E) ∞ Z →
    IsClosedSmoothEmbedding (F := E) (E := CotangentModel E) (fun z : Z ↦ z.1) →
      (Form.pullback (E := E) (fun z : Z ↦ z.1)
        (tautologicalForm (E := E) (M := M)) : Form E Z 1) = 0

/-- Corollary 3.7. The conormal inclusion has half the ambient dimension
and pulls back the canonical symplectic form to zero. -/
def conormalLagrangianStatement (S : ClosedSubmanifold F N E M) : Prop :=
  let Z := ↥(conormalBundleSet S)
  ∃ charts : ChartedSpace E Z,
    letI : ChartedSpace E Z := charts
    IsManifold 𝓘(ℝ, E) ∞ Z ∧
    IsClosedSmoothEmbedding (F := E) (E := CotangentModel E) (fun z : Z ↦ z.1) ∧
    (2 * Module.finrank ℝ E = Module.finrank ℝ (CotangentModel E)) ∧
    (Form.pullback (E := E) (fun z : Z ↦ z.1)
      (canonicalCotangentForm (E := E) (M := M)) : Form E Z 2) = 0

local instance graphProductCharts : ChartedSpace (E × F) (M × N) := by
  change ChartedSpace (ModelProd E F) (M × N)
  infer_instance

/-- The product form pr₁* w₁ − pr₂* w₂. -/
def twistedProductForm (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    Form (E × F) (M × N) 2 :=
  Form.pullback (fun p : M × N ↦ p.1) w₁.form -
    Form.pullback (fun p : M × N ↦ p.2) w₂.form

/-- Proposition 3.8. The graph is identified with M by its first projection. -/
def graphLagrangianStatement (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : Prop :=
  Module.finrank ℝ E = Module.finrank ℝ F →
    (IsSymplectomorphism w₁ w₂ f ↔
      let graph := fun p : M ↦ (p, f p)
      IsClosedSmoothEmbedding (E := E × F) (F := E) graph ∧
      (2 * Module.finrank ℝ E = Module.finrank ℝ (E × F)) ∧
      (Form.pullback (E := E) graph (twistedProductForm w₁ w₂) : Form E M 2) = 0)

end CannasHarness.Smooth
