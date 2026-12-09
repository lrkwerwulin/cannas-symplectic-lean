import CannasHarness.CodexAIGCWeinstein

/-! Cannas §9.3, printed p.53/PDF61:b012: the actual diagonal and
cotangent-zero neighborhoods. This is a theorem statement, not a proof. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09Diagonal
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance diagonalProductCharts : ChartedSpace (E × E) (M × M) := by
  change ChartedSpace (ModelProd E E) (M × M)
  infer_instance

/-- The sign is the printed pr₁*ω minus pr₂*ω on the actual product. -/
def diagonalProductForm (w : SymplecticForm E M) : Form (E × E) (M × M) 2 :=
  Form.pullback (E := E × E) Prod.fst w.form - Form.pullback (E := E × E) Prod.snd w.form

/-- Both neighborhoods are genuine open sets, given by the source and
target of an actual open partial homeomorphism whose two directions are
smooth there. The entire diagonal maps pointwise to the bundle zero
section and the equality of the two actual forms is required on the
entire source. -/
def weinsteinDiagonalNeighborhoodStatement [CompactSpace M] (w : SymplecticForm E M) : Prop :=
  ∃ φ : OpenPartialHomeomorph (M × M) (CotangentBundle E M),
    range (fun p : M => (p,p)) ⊆ φ.source ∧
    range (cotangentZero (F := E) (N := M)) ⊆ φ.target ∧
    (∀ p : M, φ (p,p) = cotangentZero p) ∧
    ContMDiffOn 𝓘(ℝ,E × E) 𝓘(ℝ,CotangentModel E) ∞ φ φ.source ∧
    ContMDiffOn 𝓘(ℝ,CotangentModel E) 𝓘(ℝ,E × E) ∞ φ.symm φ.target ∧
    ∀ q ∈ φ.source,
      Form.pullback (E := E × E) φ (canonicalCotangentForm (E := E) (M := M)) q =
        diagonalProductForm w q

#print axioms diagonalProductForm
#print axioms weinsteinDiagonalNeighborhoodStatement
end CannasHarness.Smooth.Ch09Diagonal
