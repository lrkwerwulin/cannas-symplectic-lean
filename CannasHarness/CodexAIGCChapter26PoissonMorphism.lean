import CannasHarness.CodexAIGCChapter26BracketChart

/-! §26.1, PDF172:b007–009: compatibility of the native Hamiltonian
assignment with brackets, with the sign determined by ιₓω=dH. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HamiltonianExact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The canonical native Hamiltonian field, bundled with its actual smoothness. -/
def ch26SmoothHamiltonianField (w : SymplecticForm E M) (H : SmoothHamiltonians E M) :
    SmoothVectorField E M :=
  (hamiltonianVector_hasSmoothRepresentative w H).choose

theorem ch26SmoothHamiltonianField_eq (w : SymplecticForm E M) (H : SmoothHamiltonians E M) :
    (ch26SmoothHamiltonianField w H).atPoint = hamiltonianVector w H.1 :=
  (hamiltonianVector_hasSmoothRepresentative w H).choose_spec.1

theorem ch26SmoothHamiltonianField_generates (w : SymplecticForm E M) (H : SmoothHamiltonians E M) :
    IsHamiltonianVectorField w H.1 (ch26SmoothHamiltonianField w H) :=
  (hamiltonianVector_hasSmoothRepresentative w H).choose_spec.2

/-- The textbook Poisson expression really is a smooth scalar function. -/
theorem ch26PoissonBracket_smooth (w : SymplecticForm E M) (F G : SmoothHamiltonians E M) :
    ContMDiff IE 𝓘(ℝ,ℝ) ∞ (poissonBracket w F.1 G.1) := by
  let X := ch26SmoothHamiltonianField w G
  let Y := ch26SmoothHamiltonianField w F
  let x : HamiltonianFields w := ⟨X,G.1,ch26SmoothHamiltonianField_generates w G⟩
  let y : HamiltonianFields w := ⟨Y,F.1,ch26SmoothHamiltonianField_generates w F⟩
  obtain ⟨Z,_,hZ⟩ := ch26_bracketHamiltonian w X Y
    (HamiltonianFields.incl w x).2 (HamiltonianFields.incl w y).2
  have h := hZ.1
  change ContMDiff IE 𝓘(ℝ,ℝ) ∞ (fun q => w.form.eval₂ q (Y.atPoint q) (X.atPoint q)) at h
  have hX : X.atPoint = hamiltonianVector w G.1 := ch26SmoothHamiltonianField_eq w G
  have hY : Y.atPoint = hamiltonianVector w F.1 := ch26SmoothHamiltonianField_eq w F
  rwa [hX,hY] at h

/-- With ιₓω=dH and {F,G}=ω(X_F,X_G), the native bracket is reversed. -/
theorem ch26HamiltonianVector_poisson_eq_reverse_bracket
    (w : SymplecticForm E M) (F G : SmoothHamiltonians E M) :
    hamiltonianVector w (poissonBracket w F.1 G.1) =
      VectorField.mlieBracket IE (hamiltonianVector w G.1) (hamiltonianVector w F.1) := by
  let X := ch26SmoothHamiltonianField w G
  let Y := ch26SmoothHamiltonianField w F
  let x : HamiltonianFields w := ⟨X,G.1,ch26SmoothHamiltonianField_generates w G⟩
  let y : HamiltonianFields w := ⟨Y,F.1,ch26SmoothHamiltonianField_generates w F⟩
  have hX : X.atPoint = hamiltonianVector w G.1 := ch26SmoothHamiltonianField_eq w G
  have hY : Y.atPoint = hamiltonianVector w F.1 := ch26SmoothHamiltonianField_eq w F
  obtain ⟨Z,hZ,hgen⟩ := ch26_bracketHamiltonian w X Y
    (HamiltonianFields.incl w x).2 (HamiltonianFields.incl w y).2
  have hg := hamiltonianVector_eq_of_generates w _ Z hgen
  rw [hX,hY] at hg hZ
  exact hg.trans (funext hZ)

/-- Explicit sign against the usual Mathlib order of the manifold Lie bracket. -/
theorem ch26HamiltonianVector_poisson_eq_neg_bracket
    (w : SymplecticForm E M) (F G : SmoothHamiltonians E M) (p : M) :
    hamiltonianVector w (poissonBracket w F.1 G.1) p =
      -(VectorField.mlieBracket IE (hamiltonianVector w F.1) (hamiltonianVector w G.1) p) := by
  rw [ch26HamiltonianVector_poisson_eq_reverse_bracket w F G, VectorField.mlieBracket_swap]
  rfl

#print axioms ch26PoissonBracket_smooth
#print axioms ch26HamiltonianVector_poisson_eq_reverse_bracket
#print axioms ch26HamiltonianVector_poisson_eq_neg_bracket
end CannasHarness.Smooth.Ch26HamiltonianExact
