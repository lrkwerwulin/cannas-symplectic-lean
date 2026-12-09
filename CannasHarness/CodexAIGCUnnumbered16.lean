import CannasHarness.CodexAIGCKahler

/-!
# Unnumbered local and global Kähler potentials

* §16.3, printed p. 93 (PDF p. 101): cannas-lsg-2006:p000101:b001.
* §16.4, printed p. 94 (PDF p. 102): cannas-lsg-2006:p000102:b005.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A local potential is smooth on the given open set, on which its real
potential form agrees pointwise with the specified form. -/
def IsKahlerPotentialOn (J : AlmostComplexStructure E M) (w : Form E M 2)
    (ρ : M → ℝ) (U : Set M) : Prop :=
  ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ U ∧
    ∀ p ∈ U, w p = potentialForm J ρ p

/-- A global potential is smooth on all of the manifold and gives the
specified form itself. When applied to a Kähler form, take `w.form`. -/
def IsKahlerPotential (J : AlmostComplexStructure E M) (w : Form E M 2)
    (ρ : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ ∧ w = potentialForm J ρ

/-- A cover-free packaging of the local conclusion of Theorem 16.5. -/
def HasLocalKahlerPotentials (J : AlmostComplexStructure E M) (w : Form E M 2) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ ρ : M → ℝ, IsKahlerPotentialOn J w ρ U

theorem IsKahlerPotential.on (J : AlmostComplexStructure E M)
    (w : Form E M 2) (ρ : M → ℝ) (U : Set M) (h : IsKahlerPotential J w ρ) :
    IsKahlerPotentialOn J w ρ U :=
  ⟨h.1.contMDiffOn, fun p _ ↦ congrFun h.2 p⟩

/-- For an actual Kähler form, a global potential satisfies the positivity
condition in the preceding numbered definition used by §16.3. -/
theorem IsKahlerPotential.strictlyPlurisubharmonic
    (J : AlmostComplexStructure E M) (w : SymplecticForm E M) (ρ : M → ℝ)
    (h : IsKahlerPotential J w.form ρ) (hw : IsKahler J w) :
    IsStrictlyPlurisubharmonic J ρ := by
  obtain ⟨g, hg⟩ := hw.compatible
  refine ⟨h.1, fun p v hv ↦ ?_⟩
  rw [← h.2, ← hg p v v]
  exact (g.metric p).positive v hv

theorem localKahlerPotentialStatement_iff_hasLocalKahlerPotentials
    (J : AlmostComplexStructure E M) (w : Form E M 2) :
    localKahlerPotentialStatement J w ↔
      (J.IsIntegrable → Form.IsSmooth w → Form.IsClosed w → IsRealElevenForm J w →
        HasLocalKahlerPotentials J w) :=
  Iff.rfl

end CannasHarness.Smooth
