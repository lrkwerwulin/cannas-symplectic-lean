import CannasHarness.Chapter19ActualFiniteParticleNewtonEL
import CannasHarness.Chapter19ActualParticleLegendre

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter19ActualParticleLegendreRaw
open Chapter19ActualFiniteParticleNewtonEL Chapter19ActualParticleLegendre

theorem raw_native_particle_legendre_fiber {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleTangent n)
    (u : Configuration n) :
    ((actualPositiveParticleLegendreDiffeomorph m hm q).snd u : ℝ) =
      mfderiv 𝓘(ℝ,Configuration n) 𝓘(ℝ,ℝ)
        (fun w : Configuration n =>
          (∑ j, (m j / 2) * ‖particleRead j w‖ ^ 2) - V q.proj) q.snd u :=
  (DFunLike.congr_fun (actualParticleLegendre_fiber_derivative m V q) u).symm

theorem raw_native_particle_legendre_inverse {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (q : ParticleCotangent n) (j : Fin n × Fin 3) :
    let v : Configuration n := ((actualPositiveParticleLegendreDiffeomorph m hm).symm q).snd
    v j = (m j.1)⁻¹ * actualParticleRieszInverse n q.snd j := by
  let p : ConfigDual n := q.snd
  change (actualParticleMassScale (fun i => (m i)⁻¹) (actualParticleRieszInverse n p)) j =
    (m j.1)⁻¹ * actualParticleRieszInverse n p j
  exact actualParticleMassScale_apply (fun i => (m i)⁻¹) (actualParticleRieszInverse n p) j

#print axioms raw_native_particle_legendre_fiber
#print axioms raw_native_particle_legendre_inverse
end CannasHarness.Chapter19ActualParticleLegendreRaw
