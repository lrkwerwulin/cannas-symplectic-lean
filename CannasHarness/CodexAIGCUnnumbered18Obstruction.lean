import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCCohomology

/-! Cannas da Silva, §18.1, printed p. 106, physical p. 114, unnumbered
blocks b008, b009 and b013. The exactness criterion below uses the
actual scalar differential, not the definition of being Hamiltonian.
The class uses the book harness's existing de Rham quotient. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The genuine differential of a real-valued function as a one-form. -/
def scalarDifferentialForm (H : M → ℝ) : Form E M 1 :=
  fun p => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p)

theorem hamiltonianVectorField_iff_contraction_scalarDifferential (w : SymplecticForm E M)
    (H : M → ℝ) (X : SmoothVectorField E M) :
    IsHamiltonianVectorField w H X ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H ∧ Form.contract w.form X.atPoint = scalarDifferentialForm H := by
  constructor
  · rintro ⟨hH, hX⟩
    refine ⟨hH, ?_⟩
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : ![v 0] = v := by
      funext i
      fin_cases i
      rfl
    rw [← hv]
    exact hX p (v 0)
  · rintro ⟨hH, hX⟩
    refine ⟨hH, fun p v => ?_⟩
    exact congrArg (fun a : Form E M 1 => a p ![v]) hX

/-- The existential exactness criterion of the unnumbered §18.1 summary. -/
theorem exists_hamiltonian_iff_contraction_scalarExact (w : SymplecticForm E M)
    (X : SmoothVectorField E M) :
    (∃ H : M → ℝ, IsHamiltonianVectorField w H X) ↔
      ∃ H : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H ∧
        Form.contract w.form X.atPoint = scalarDifferentialForm H :=
  exists_congr fun H => hamiltonianVectorField_iff_contraction_scalarDifferential w H X

/-- Chartwise closedness implies vanishing of the exterior derivative
used in the existing de Rham quotient. -/
theorem exteriorDerivative_eq_zero_of_isClosed {a : Form E M 1} (ha : Form.IsClosed a) :
    Form.exteriorDerivative a = 0 := by
  funext p
  have h := ha p (chartAt E p p)
    ((chartAt E p).map_source (mem_chart_source E p))
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart a p) (chartAt E p).target (chartAt E p p))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) p) = 0
  rw [h]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The closed contraction's actual cocycle, assuming smoothness of the
contraction in the atlas. The separate closure hypothesis is the
existing model's predicate for a symplectic vector field. -/
def contractionDeRhamCocycle (w : SymplecticForm E M) (X : SmoothVectorField E M)
    (hs : Form.IsSmooth (Form.contract w.form X.atPoint))
    (hx : IsSymplecticVectorField w X) : deRhamCocycles E M univ 1 := by
  refine ⟨Form.contract w.form X.atPoint, Submodule.subset_span ?_⟩
  refine ⟨fun p => (hs p).mono inter_subset_left, fun p _ => ?_⟩
  exact congrFun (exteriorDerivative_eq_zero_of_isClosed hx) p

/-- The contraction class in the previously constructed global H¹. -/
def contractionDeRhamClass (w : SymplecticForm E M) (X : SmoothVectorField E M)
    (hs : Form.IsSmooth (Form.contract w.form X.atPoint))
    (hx : IsSymplecticVectorField w X) : DeRhamCohomology E M univ 1 :=
  deRhamClass (contractionDeRhamCocycle w X hs hx)

theorem contractionDeRhamClass_eq_zero_iff (w : SymplecticForm E M)
    (X : SmoothVectorField E M) (hs : Form.IsSmooth (Form.contract w.form X.atPoint))
    (hx : IsSymplecticVectorField w X) :
    contractionDeRhamClass w X hs hx = 0 ↔
      Form.contract w.form X.atPoint ∈ deRhamBoundaries E M univ 1 := by
  exact Submodule.Quotient.mk_eq_zero _

#print axioms hamiltonianVectorField_iff_contraction_scalarDifferential
#print axioms exists_hamiltonian_iff_contraction_scalarExact
#print axioms exteriorDerivative_eq_zero_of_isClosed
#print axioms contractionDeRhamClass
#print axioms contractionDeRhamClass_eq_zero_iff

end CannasHarness.Smooth
