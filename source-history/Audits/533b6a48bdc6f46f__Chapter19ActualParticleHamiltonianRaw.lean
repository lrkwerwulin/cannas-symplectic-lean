import CannasHarness.Chapter19ActualFiniteParticleNewtonEL
import CannasHarness.Chapter19ActualParticleLegendre
import CannasHarness.Chapter19ActualParticleHamiltonian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter19ActualParticleHamiltonianRaw
open Chapter19ActualFiniteParticleNewtonEL Chapter19ActualParticleLegendre
  Chapter19ActualParticleHamiltonian
local notation "IC" n => ModelWithCorners.prod 𝓘(ℝ,Configuration n) 𝓘(ℝ,ConfigDual n)

theorem raw_literal_dual_kinetic_and_potential {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleCotangent n) :
    let v : Configuration n := (actualParticleLegendreInverse m q).snd
    (1/2 : ℝ) * q.snd v + V q.proj =
      q.snd v - actualParticleLagrangian m V q.proj v :=
  actualParticleHamiltonian_literal_dual_value m hm V q

theorem raw_literal_signed_particle_Hamilton {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleCotangent n)
    (hV : DifferentiableAt ℝ V q.proj) (u : Phase n) :
    actualParticleCanonicalTwo q
        ![(actualParticleMassDualInverse m q.snd,-fderiv ℝ V q.proj),u] =
      mfderiv (IC n) 𝓘(ℝ,ℝ) (actualParticleHamiltonian m V) q u :=
  actualParticleHamiltonField_contract m hm V q hV u

#print axioms raw_literal_dual_kinetic_and_potential
#print axioms raw_literal_signed_particle_Hamilton
end CannasHarness.Chapter19ActualParticleHamiltonianRaw
