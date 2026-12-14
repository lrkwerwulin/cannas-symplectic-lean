import CannasHarness.Chapter19ActualFiniteParticleNewtonEL

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter19ActualFiniteParticleNewtonELRaw
open Chapter19ActualFiniteParticleNewtonEL
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_literal_kinetic_velocity_block {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : Configuration n) (i : Fin n) (u : Body) :
    (mfderiv 𝓘(ℝ,Configuration n) IR
      (fun w : Configuration n => (∑ j, (m j / 2) * ‖particleRead j w‖ ^ 2)-V x)
      v (particleInsert i u) : ℝ) =
      m i * inner ℝ (particleRead i v) u := by
  have h := DFunLike.congr_fun (actualParticleVelocityPartial_exact m V x v i) u
  exact h

theorem raw_literal_newton_euler_lagrange {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : ℝ → Configuration n) (s : Set ℝ)
    (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hV : DifferentiableAt ℝ V (x t))
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r) (ha : HasDerivWithinAt v a s t) :
    (∀ i : Fin n,
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticlePositionPartial m V (x t) (derivWithin x s t) i) ↔
    (∀ i : Fin n, m i • derivWithin (derivWithin (fun r => particleRead i (x r)) s) s t =
      -actualParticlePotentialGradient V (x t) i) :=
  actualParticleNewton_iff_EulerLagrange m V x v s t a hu ht hV hx ha

#print axioms raw_literal_kinetic_velocity_block
#print axioms raw_literal_newton_euler_lagrange
end CannasHarness.Chapter19ActualFiniteParticleNewtonELRaw
