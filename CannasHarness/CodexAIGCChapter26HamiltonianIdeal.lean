import CannasHarness.CodexAIGCChapter26SymplecticLie
import CannasHarness.CodexAIGCChapter26PoissonLie
import Mathlib.Algebra.Lie.Ideal

/-! §26.1 PDF172:b006–009 and Corollary 18.4:
the genuine Hamiltonian fields are an ideal of the native symplectic Lie algebra. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HamiltonianExact
open VectorField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A" => C^∞⟮IE,M; IR,ℝ⟯

private def asHam (f : A) : SmoothHamiltonians E M := ⟨f,f.contMDiff⟩

private def assignedField (w : SymplecticForm E M) (f : A) : HamiltonianFields w :=
  ⟨ch26SmoothHamiltonianField w (asHam f), f, ch26SmoothHamiltonianField_generates w (asHam f)⟩

private def assignedSympl (w : SymplecticForm E M) (f : A) :
    ch26SymplecticSectionSubmodule w :=
  (ch26SymplecticSectionEquiv w).symm (HamiltonianFields.incl w (assignedField w f))

private theorem assignedSympl_apply (w : SymplecticForm E M) (f : A) (p : M) :
    (assignedSympl w f).1 p = hamiltonianVector w f p :=
  congrFun (ch26SmoothHamiltonianField_eq w (asHam f)) p

private def diffAt (p : M) : (M → ℝ) → E →L[ℝ] ℝ := fun f => mfderiv IE IR f p

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem diffAt_add (f g : A) (p : M) :
    diffAt (E := E) p (f+g : A) = diffAt (E := E) p f + diffAt (E := E) p g :=
  mfderiv_add (f.contMDiff.mdifferentiableAt (x := p) (by simp))
    (g.contMDiff.mdifferentiableAt (x := p) (by simp))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem diffAt_smul (r : ℝ) (f : A) (p : M) :
    diffAt (E := E) p (r • f : A) = r • diffAt (E := E) p f := by
  let L : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have h := mfderiv_comp p L.differentiableAt.mdifferentiableAt
    (f.contMDiff.mdifferentiableAt (x := p) (by simp))
  rw [mfderiv_eq_fderiv,L.fderiv] at h
  exact h

private def equivOne :
    (E →L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv

/-- The positive Hamiltonian assignment is linear; compatible bracket
signs are a separate matter and do not enter the ideal construction. -/
def ch26HamiltonianAssignLinear (w : SymplecticForm E M) :
    A →ₗ[ℝ] ch26SymplecticSectionSubmodule w where
  toFun := assignedSympl w
  map_add' f g := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (assignedSympl w (f+g)).1 p = (assignedSympl w f).1 p + (assignedSympl w g).1 p
    rw [assignedSympl_apply,assignedSympl_apply,assignedSympl_apply]
    let K := (contractionEquiv w p).symm
    let q : (E →L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) := equivOne
    change K (q (diffAt (E := E) p (f+g : A))) = K (q (diffAt (E := E) p f)) + K (q (diffAt (E := E) p g))
    rw [diffAt_add,map_add,map_add]
  map_smul' r f := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (assignedSympl w (r • f)).1 p = r • (assignedSympl w f).1 p
    rw [assignedSympl_apply,assignedSympl_apply]
    let K := (contractionEquiv w p).symm
    let q : (E →L[ℝ] ℝ) ≃L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) := equivOne
    change K (q (diffAt (E := E) p (r • f : A))) = r • K (q (diffAt (E := E) p f))
    rw [diffAt_smul,map_smul,map_smul]

theorem ch26HamiltonianAssignLinear_apply (w : SymplecticForm E M) (f : A) (p : M) :
    (ch26HamiltonianAssignLinear w f).1 p = hamiltonianVector w f p :=
  assignedSympl_apply w f p

private theorem range_hamiltonian (w : SymplecticForm E M) (X : ch26SymplecticSectionSubmodule w) :
    X ∈ (ch26HamiltonianAssignLinear w).range ↔
      ∃ H, IsHamiltonianVectorField w H (ch26SectionField X.1) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f,ch26SmoothHamiltonianField_generates w (asHam f)⟩
  · rintro ⟨H,hH⟩
    let f : A := ⟨H,hH.1⟩
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    rw [ch26HamiltonianAssignLinear_apply]
    exact congrFun (hamiltonianVector_eq_of_generates w H (ch26SectionField X.1) hH) p

private theorem actualBrackets_mem_range (w : SymplecticForm E M) (X Y : ch26SymplecticSectionSubmodule w) :
    ⁅X,Y⁆ ∈ (ch26HamiltonianAssignLinear w).range := by
  apply (range_hamiltonian w _).2
  obtain ⟨Z, hZ,hgen⟩ := ch26_bracketHamiltonian w (ch26SectionField X.1) (ch26SectionField Y.1) X.2 Y.2
  refine ⟨_, hgen.1, ?_⟩
  intro p v
  have he : (ch26SectionField (ch26SymplecticSectionBracket w X Y).1).atPoint p = Z.atPoint p :=
    (ch26SymplecticSectionBracket_apply w X Y p).trans (hZ p).symm
  change w.form.eval₂ p ((ch26SectionField (ch26SymplecticSectionBracket w X Y).1).atPoint p) v = _
  rw [he]
  exact hgen.2 p v

/-- The native Lie ideal is exactly the range of smooth Hamiltonians. -/
def ch26HamiltonianSectionIdeal (w : SymplecticForm E M) :
    LieIdeal ℝ (ch26SymplecticSectionSubmodule w) where
  toSubmodule := (ch26HamiltonianAssignLinear w).range
  lie_mem := fun {X Y} _ => actualBrackets_mem_range w X Y

/-- The bracket of any two symplectic fields lies in the Hamiltonian ideal. -/
theorem ch26_bracket_mem_HamiltonianSectionIdeal (w : SymplecticForm E M)
    (X Y : ch26SymplecticSectionSubmodule w) :
    ⁅X,Y⁆ ∈ ch26HamiltonianSectionIdeal w := actualBrackets_mem_range w X Y


/-- Membership uses the actual generator predicate (hence an exact
contraction), not a separately supplied algebraic ideal. -/
theorem ch26HamiltonianSectionIdeal_mem_iff (w : SymplecticForm E M)
    (X : ch26SymplecticSectionSubmodule w) :
    X ∈ ch26HamiltonianSectionIdeal w ↔
      ∃ H, IsHamiltonianVectorField w H (ch26SectionField X.1) :=
  range_hamiltonian w X

#print axioms ch26HamiltonianAssignLinear
#print axioms ch26HamiltonianSectionIdeal
#print axioms ch26HamiltonianSectionIdeal_mem_iff
#print axioms ch26_bracket_mem_HamiltonianSectionIdeal
end CannasHarness.Smooth.Ch26HamiltonianExact
