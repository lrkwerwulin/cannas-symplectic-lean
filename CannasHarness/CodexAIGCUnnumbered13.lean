import CannasHarness.CodexAIGCAlmostComplex

/-!
# Almost symplectic forms and compatible almost complex structures

Cannas da Silva, §13.1, printed p. 74 (PDF p. 82),
`cannas-lsg-2006:p000082:b007`, first remark. The existing
`compatibleAlmostComplexExistsStatement` already addresses the closed case
recalled at `cannas-lsg-2006:p000082:b003`.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- An almost symplectic form is smooth and nondegenerate; it need not be closed. -/
def Form.IsAlmostSymplectic (w : Form E M 2) : Prop :=
  w.IsSmooth ∧ w.IsNondegenerate

/-- Compatibility with a real two-form, by the same smooth positive
metric equation as in Definition 12.5, without requiring closedness. -/
def AlmostComplexStructure.IsCompatibleWithForm (J : AlmostComplexStructure E M)
    (w : Form E M 2) : Prop :=
  ∃ g : SmoothRiemannianMetric E M,
    ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p),
      (g.metric p).bilinear u v = Form.eval₂ w p u (J.endomorphism p v)

theorem AlmostComplexStructure.isCompatibleWithForm_iff (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) :
    J.IsCompatibleWithForm w.form ↔ J.IsCompatible w :=
  Iff.rfl

theorem SymplecticForm.isAlmostSymplectic (w : SymplecticForm E M) :
    w.form.IsAlmostSymplectic :=
  ⟨w.isSymplectic.1, w.isSymplectic.2.2⟩

/-- Positivity of the associated metric already forces the left radical
of the real two-form to vanish. -/
theorem AlmostComplexStructure.IsCompatibleWithForm.nondegenerate
    {J : AlmostComplexStructure E M} {w : Form E M 2}
    (h : J.IsCompatibleWithForm w) : w.IsNondegenerate := by
  obtain ⟨g, hg⟩ := h
  intro p u hu
  by_contra hne
  have hp := (g.metric p).positive u hne
  rw [hg p u u, hu] at hp
  exact (lt_irrefl 0) hp

/-- Statement of the first remark to §13.1: the symplectic compatibility
construction only needs a smooth nondegenerate form. The existence
assertion is stated here, not used as an axiom. -/
def almostSymplecticCompatibleExistsStatement [T2Space M] [SecondCountableTopology M]
    (w : Form E M 2) : Prop :=
  w.IsAlmostSymplectic → ∃ J : AlmostComplexStructure E M, J.IsCompatibleWithForm w

/-- Restricting this stronger statement to a closed form recovers the
existing existence statement, without postulating the stronger statement. -/
theorem compatibleAlmostComplexExists_of_almostSymplectic
    [T2Space M] [SecondCountableTopology M] (w : SymplecticForm E M)
    (h : almostSymplecticCompatibleExistsStatement w.form) :
    compatibleAlmostComplexExistsStatement w := by
  obtain ⟨J, hJ⟩ := h w.isAlmostSymplectic
  exact ⟨J, (J.isCompatibleWithForm_iff w).mp hJ⟩

#print axioms Form.IsAlmostSymplectic
#print axioms AlmostComplexStructure.IsCompatibleWithForm
#print axioms AlmostComplexStructure.isCompatibleWithForm_iff
#print axioms SymplecticForm.isAlmostSymplectic
#print axioms AlmostComplexStructure.IsCompatibleWithForm.nondegenerate
#print axioms almostSymplecticCompatibleExistsStatement
#print axioms compatibleAlmostComplexExists_of_almostSymplectic

end CannasHarness.Smooth
