import CannasHarness.CodexAIGCHamiltonian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Original Homework 13(a), PDF120:b003-b004(a), print112.
Actual Euclidean rod position, actual angular velocity and conjugate
momentum, and the literal kinetic-plus-potential Hamiltonian convention.
No global cotangent flow or complete integrability is claimed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumEnergy

abbrev PhysicalPlane := EuclideanSpace ℝ (Fin 2)

/-- Position of the bob relative to the suspension point, angle from downward vertical. -/
def rodPosition (length θ : ℝ) : PhysicalPlane :=
  WithLp.toLp 2 ![length * Real.sin θ,-length * Real.cos θ]

/-- Actual Euclidean velocity corresponding to angular velocity v. -/
def rodVelocity (length θ v : ℝ) : PhysicalPlane :=
  WithLp.toLp 2 ![length * Real.cos θ * v,length * Real.sin θ * v]

theorem rodPosition_hasDerivAt (length θ : ℝ) :
    HasDerivAt (rodPosition length) (rodVelocity length θ 1) θ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have h : HasDerivAt (fun t : ℝ => ![length * Real.sin t,-length * Real.cos t])
      ![length * Real.cos θ,length * Real.sin θ] θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).const_mul length
    · change HasDerivAt (fun x : ℝ => -length * Real.cos x) (length * Real.sin θ) θ
      simpa only [neg_mul_neg] using (Real.hasDerivAt_cos θ).const_mul (-length)
  have he := e.hasFDerivAt.comp_hasDerivAt θ h
  change HasDerivAt (rodPosition length) (e ![length * Real.cos θ,length * Real.sin θ]) θ at he
  apply he.congr_deriv
  change WithLp.toLp 2 ![length * Real.cos θ,length * Real.sin θ] = rodVelocity length θ 1
  simp only [rodVelocity,mul_one]

/-- The input angle curve is arbitrary; the physical velocity is proved by chain rule. -/
theorem rodPosition_curve_hasDerivAt (length : ℝ) {angle : ℝ → ℝ} {t v : ℝ}
    (h : HasDerivAt angle v t) :
    HasDerivAt (fun s => rodPosition length (angle s))
      (rodVelocity length (angle t) v) t := by
  have hc := (rodPosition_hasDerivAt length (angle t)).scomp t h
  have he : v • rodVelocity length (angle t) 1 = rodVelocity length (angle t) v := by
    ext i
    fin_cases i <;> simp [rodVelocity] <;> ring
  simpa only [Function.comp_def,he] using hc

theorem rodVelocity_norm_sq (length θ v : ℝ) :
    ‖rodVelocity length θ v‖ ^ 2 = length ^ 2 * v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  change |length * Real.cos θ * v| ^ 2 + |length * Real.sin θ * v| ^ 2 = _
  rw [sq_abs,sq_abs]
  calc
    (length * Real.cos θ * v)^2 + (length * Real.sin θ * v)^2 =
      (length^2 * v^2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = length^2 * v^2 := by rw [Real.sin_sq_add_cos_sq,mul_one]

/-- Gravitational potential, with its zero at the bottom, from actual Euclidean height. -/
def gravitationalPotential (mass length θ : ℝ) : ℝ :=
  mass * (rodPosition length θ 1 + length)

theorem gravitationalPotential_eq (mass length θ : ℝ) :
    gravitationalPotential mass length θ = mass * length * (1-Real.cos θ) := by
  simp [gravitationalPotential,rodPosition]
  ring

/-- Genuine kinetic energy of the bob in the Euclidean metric. -/
def kineticEnergy (mass length θ v : ℝ) : ℝ :=
  mass / 2 * ‖rodVelocity length θ v‖ ^ 2

theorem kineticEnergy_eq (mass length θ v : ℝ) :
    kineticEnergy mass length θ v = mass * length^2 * v^2 / 2 := by
  rw [kineticEnergy,rodVelocity_norm_sq]
  ring

/-- The actual mechanical Lagrangian, kinetic minus gravitational potential. -/
def lagrangian (mass length θ v : ℝ) : ℝ :=
  kineticEnergy mass length θ v - gravitationalPotential mass length θ

theorem lagrangian_eq (mass length θ v : ℝ) :
    lagrangian mass length θ v =
      mass * length^2 * v^2 / 2 - mass * length * (1-Real.cos θ) := by
  rw [lagrangian,kineticEnergy_eq,gravitationalPotential_eq]

/-- The velocity derivative is calculated, not posited as a momentum convention. -/
theorem lagrangian_velocity_hasDerivAt (mass length θ v : ℝ) :
    HasDerivAt (lagrangian mass length θ) (mass * length^2 * v) v := by
  have he : lagrangian mass length θ = fun w : ℝ =>
      mass * length^2 * w^2 / 2 - mass * length * (1-Real.cos θ) :=
    funext (lagrangian_eq mass length θ)
  rw [he]
  have h := (((hasDerivAt_id v).pow 2).const_mul (mass * length^2)).div_const 2
  apply (h.sub_const (mass * length * (1-Real.cos θ))).congr_deriv
  dsimp
  ring

def angularMomentum (mass length θ v : ℝ) : ℝ :=
  deriv (lagrangian mass length θ) v

theorem angularMomentum_eq (mass length θ v : ℝ) :
    angularMomentum mass length θ v = mass * length^2 * v :=
  (lagrangian_velocity_hasDerivAt mass length θ v).deriv

/-- Exactly the Hamiltonian printed in Homework13(a). -/
def printedHamiltonian (mass length θ ξ : ℝ) : ℝ :=
  ξ^2 / (2 * mass * length^2) + mass * length * (1-Real.cos θ)

theorem kineticEnergy_in_momentum (mass length θ v : ℝ) (hm : 0 < mass) (hl : 0 < length) :
    kineticEnergy mass length θ v =
      angularMomentum mass length θ v ^ 2 / (2 * mass * length^2) := by
  rw [kineticEnergy_eq,angularMomentum_eq]
  field_simp

/-- The original kinetic-plus-potential assertion, for the actual physical velocity
and the actual Lagrangian conjugate momentum. -/
theorem homework13a_physical_energy (mass length θ v : ℝ)
    (hm : 0 < mass) (hl : 0 < length) :
    printedHamiltonian mass length θ (angularMomentum mass length θ v) =
      kineticEnergy mass length θ v + gravitationalPotential mass length θ := by
  rw [printedHamiltonian,← kineticEnergy_in_momentum mass length θ v hm hl,
    gravitationalPotential_eq]

/-- Full inverse of the actual velocity-to-momentum Legendre map for every
positive mass and rod length. -/
theorem angularMomentum_inverse (mass length θ ξ : ℝ) (hm : 0 < mass) (hl : 0 < length) :
    angularMomentum mass length θ (ξ / (mass * length^2)) = ξ := by
  rw [angularMomentum_eq]
  field_simp

/-- The true Legendre energy, no chosen primitive or energy formula assumed. -/
theorem homework13a_legendre_energy (mass length θ ξ : ℝ)
    (hm : 0 < mass) (hl : 0 < length) :
    ξ * (ξ / (mass * length^2)) - lagrangian mass length θ (ξ / (mass * length^2)) =
      printedHamiltonian mass length θ ξ := by
  rw [lagrangian_eq,printedHamiltonian]
  field_simp
  ring

/-- Literal downward gravitational force, in the same genuine Euclidean metric. -/
def gravityForce (mass : ℝ) : PhysicalPlane := WithLp.toLp 2 ![0,-mass]

theorem gravity_force_work (mass length θ v : ℝ) :
    inner ℝ (gravityForce mass) (rodVelocity length θ v) =
      -(mass * length * Real.sin θ) * v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,
    gravityForce,rodVelocity]
  ring

theorem gravitationalPotential_hasDerivAt (mass length θ : ℝ) :
    HasDerivAt (gravitationalPotential mass length) (mass * length * Real.sin θ) θ := by
  have he : gravitationalPotential mass length = fun t : ℝ =>
      mass * length * (1-Real.cos t) := funext (gravitationalPotential_eq mass length)
  rw [he]
  apply (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul
    (mass * length)).congr_deriv
  ring

/-- Force equals minus the potential derivative along any actual differentiable
motion constrained by the rigid rod. This is the physical conservativity check. -/
theorem gravitational_work_potential_curve (mass length : ℝ)
    {angle : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt angle v t) :
    HasDerivAt (fun s => gravitationalPotential mass length (angle s))
      (-inner ℝ (gravityForce mass) (rodVelocity length (angle t) v)) t := by
  have hc := (gravitationalPotential_hasDerivAt mass length (angle t)).comp t h
  apply hc.congr_deriv
  rw [gravity_force_work]
  ring

#print axioms gravitational_work_potential_curve
#print axioms rodPosition_hasDerivAt
#print axioms rodPosition_curve_hasDerivAt
#print axioms rodVelocity_norm_sq
#print axioms gravitationalPotential_eq
#print axioms kineticEnergy_in_momentum
#print axioms angularMomentum_inverse
#print axioms homework13a_physical_energy
#print axioms homework13a_legendre_energy
end CannasHarness.Smooth.Ch18PendulumEnergy
