import CannasHarness.CodexAIGCChapter26PoissonMorphism

/-! §18.3 (PDF117:b001,b006) explicitly gives the anti-homomorphism
with the ordinary commutator (PDF116). Thus for the same-order vector
field bracket in §26.1 (PDF172:b007–009) we use minus the generator. -/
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

/-- Sign-correct same-order bracket compatibility of the negative
Hamiltonian generator on actual smooth scalar functions. -/
theorem ch26NegativeHamiltonianVector_bracket
    (w : SymplecticForm E M) (F G : SmoothHamiltonians E M) (p : M) :
    -(hamiltonianVector w (poissonBracket w F.1 G.1) p) =
      mlieBracket IE (-hamiltonianVector w F.1) (-hamiltonianVector w G.1) p := by
  let U := hamiltonianVector w F.1
  let V := hamiltonianVector w G.1
  have hU : MDifferentiableAt IE (𝓘(ℝ,E)).tangent (fun q => (⟨q,U q⟩ : TangentBundle IE M)) p := by
    have h := (ch26SmoothHamiltonianField w F).smooth.mdifferentiableAt (x := p) (by simp)
    rw [ch26SmoothHamiltonianField_eq] at h
    exact h
  have hV : MDifferentiableAt IE (𝓘(ℝ,E)).tangent (fun q => (⟨q,V q⟩ : TangentBundle IE M)) p := by
    have h := (ch26SmoothHamiltonianField w G).smooth.mdifferentiableAt (x := p) (by simp)
    rw [ch26SmoothHamiltonianField_eq] at h
    exact h
  have h₁ := mlieBracket_const_smul_left (c := (-1 : ℝ)) (W := -V) hU
  have h₂ := mlieBracket_const_smul_right (c := (-1 : ℝ)) (V := U) hV
  have hn (Z : (q : M) → TangentSpace IE q) : (-1 : ℝ) • Z = -Z := by
    funext q
    exact neg_one_smul ℝ (Z q)
  rw [hn U,neg_one_smul] at h₁
  rw [hn V,neg_one_smul] at h₂
  rw [ch26HamiltonianVector_poisson_eq_neg_bracket w F G p]
  change -(-(mlieBracket IE U V p)) = mlieBracket IE (-U) (-V) p
  rw [h₁,h₂]

#print axioms ch26NegativeHamiltonianVector_bracket
end CannasHarness.Smooth.Ch26HamiltonianExact
