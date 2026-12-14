import CannasHarness.Chapter19ActualFiniteParticleNewtonEL
import CannasHarness.Chapter19ActualParticleLegendre
import CannasHarness.Chapter19ActualParticleHamiltonian
import CannasHarness.Chapter19ActualParticleTrajectoryHamilton

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Chapter19ActualParticleTrajectoryHamiltonRaw
open Chapter19ActualFiniteParticleNewtonEL Chapter19ActualParticleLegendre
  Chapter19ActualParticleHamiltonian Chapter19ActualParticleTrajectoryHamilton
local notation "IC" n => ModelWithCorners.prod 𝓘(ℝ,Configuration n) 𝓘(ℝ,ConfigDual n)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_literal_path_legendre_native_velocity {n : ℕ} (m : Fin n → ℝ)
    (x v : ℝ → Configuration n) (s : Set ℝ) (t : ℝ) (a : Configuration n)
    (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hx : HasDerivWithinAt x (v t) s t) (ha : HasDerivWithinAt v a s t) :
    (mfderivWithin IR (IC n)
      (fun r : ℝ => actualParticleLegendre m (⟨x r,v r⟩ : ParticleTangent n)) s t
      (1 : ℝ) : Configuration n × ConfigDual n) =
      (v t,actualParticleMassDual m a) :=
  actualParticleLegendrePath_native_velocity m x v s t a hu ht hx ha

theorem raw_literal_particle_EL_moment_equation {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (x v : ℝ → Configuration n)
    (s : Set ℝ) (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hV : DifferentiableAt ℝ V (x t))
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r) (ha : HasDerivWithinAt v a s t) :
    let g : ℝ → ParticleCotangent n :=
      fun r => actualParticleLegendre m (⟨x r,v r⟩ : ParticleTangent n)
    (∀ i : Fin n,
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticlePositionPartial m V (x t) (derivWithin x s t) i) ↔
    (∀ u : Phase n, actualParticleCanonicalTwo (g t)
        ![(mfderivWithin IR (IC n) g s t (1 : ℝ) : Phase n),u] =
      mfderiv (IC n) IR (actualParticleHamiltonian m V) (g t) u) :=
  actualParticleEulerLagrange_iff_nativeCanonical m hm V x v s t a hu ht hV hx ha

#print axioms raw_literal_path_legendre_native_velocity
#print axioms raw_literal_particle_EL_moment_equation
end CannasHarness.Chapter19ActualParticleTrajectoryHamiltonRaw
