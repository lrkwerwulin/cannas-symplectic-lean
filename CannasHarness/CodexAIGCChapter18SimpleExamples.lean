import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic
import CannasHarness.CodexAIGCUnnumbered26TorusSmooth
import CannasHarness.CodexAIGCHamiltonian

/-! # One-degree-of-freedom integrable systems
Cannas da Silva §18.4, physical PDF 118:b005, the named simple pendulum
and harmonic oscillator (not the general criterion). PDF 120:b004(a)
specifies the simple-pendulum energy convention. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18Simple

abbrev C := Ch26TorusTranslation.CircleModel
abbrev Pendulum := CotangentBundle C Circle

local instance : IsManifold 𝓘(ℝ, CotangentModel C) ∞ Pendulum :=
  Ch02Cotangent.cotangent_manifold

/-- The canonical symplectic form on the literal cotangent bundle of the circle. -/
def pendulumForm : SymplecticForm (CotangentModel C) Pendulum :=
  ⟨canonicalCotangentForm, Ch02Cotangent.canonicalCotangentForm_isSymplectic⟩

/-- Globally defined angular coordinate on each cotangent fiber:
evaluation on the positive angular velocity of the circle. -/
def angularCovectorValue (p : Pendulum) : ℝ :=
  p.snd (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, C)
    (fun t : ℝ ↦ p.proj * Circle.exp t) 0 (show ℝ from 1))

/-- Kinetic plus potential energy, with gravity normalized as in the source. -/
def pendulumEnergy (mass length : ℝ) (p : Pendulum) : ℝ :=
  angularCovectorValue p ^ 2 / (2 * mass * length ^ 2) + mass * length * (1 - (p.proj : ℂ).re)

/-- Exact integrability statement for the concrete simple pendulum on `T*S¹`. -/
def simplePendulumIntegrableStatement : Prop :=
  ∀ mass length : ℝ, 0 < mass → 0 < length →
    ∃ S : HamiltonianSystem (CotangentModel C) Pendulum,
      S.symplectic = pendulumForm ∧ S.hamiltonian = pendulumEnergy mass length ∧
      S.IsCompletelyIntegrable

/-- The usual oscillator energy in `(q,p)` coordinates;
`k` is the spring constant. -/
def oscillatorEnergy (mass k : ℝ) (qp : ℝ × ℝ) : ℝ :=
  qp.2 ^ 2 / (2 * mass) + k * qp.1 ^ 2 / 2

/-- Exact integrability statement for the concrete planar harmonic oscillator
with the standard symplectic form `dq ∧ dp`. -/
def harmonicOscillatorIntegrableStatement : Prop :=
  ∀ mass k : ℝ, 0 < mass → 0 < k →
    ∃ S : HamiltonianSystem (ℝ × ℝ) (ℝ × ℝ),
      (∀ p u v, Form.eval₂ S.symplectic.form p u v =
        (show ℝ × ℝ from u).1 * (show ℝ × ℝ from v).2 -
          (show ℝ × ℝ from v).1 * (show ℝ × ℝ from u).2) ∧
      S.hamiltonian = oscillatorEnergy mass k ∧ S.IsCompletelyIntegrable

#print axioms pendulumForm
#print axioms angularCovectorValue
#print axioms pendulumEnergy
#print axioms simplePendulumIntegrableStatement
#print axioms oscillatorEnergy
#print axioms harmonicOscillatorIntegrableStatement
end CannasHarness.Smooth.Ch18Simple
