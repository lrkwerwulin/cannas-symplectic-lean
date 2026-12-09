import CannasHarness.CodexAIGCChapter13SphereExamples
import CannasHarness.CodexAIGCUnnumbered02CotangentSymplectic
import CannasHarness.CodexAIGCHamiltonian

/-! # Spherical pendulum
Cannas da Silva §18.4, physical PDF 118:b006 (second sentence).
The rotation momentum and its vanishing at the two poles are checked;
complete integrability is typed, not proved. Homework 18 (PDF 160:b005
and b007) fixes the normalization of energy and rotation momentum. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold
open Metric

namespace CannasHarness.Smooth.Ch18Pendulum

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Model := EuclideanSpace ℝ (Fin 2)
abbrev Sphere := Ch13Sphere.UnitSphere 2
abbrev Phase := CotangentBundle Model Sphere

local instance : IsManifold 𝓘(ℝ, CotangentModel Model) ∞ Phase :=
  Ch02Cotangent.cotangent_manifold

/-- Positive rotation by `t` about the vertical axis, restricted to
the round unit sphere. -/
def rotationOrbit (x : Sphere) (t : ℝ) : Sphere :=
  ⟨WithLp.toLp 2 ![Real.cos t * x.val 0 - Real.sin t * x.val 1,
    Real.sin t * x.val 0 + Real.cos t * x.val 1, x.val 2], by
    change _ ∈ sphere (0 : Ambient) 1
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖x.val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (show x.val ∈ sphere (0 : Ambient) 1 from x.property)
    have hn := congrArg (fun r : ℝ ↦ r ^ 2) hx
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn ⊢
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead] at *
    rw [← hn]
    change (Real.cos t * x.val 0 - Real.sin t * x.val 1)^2 +
      (Real.sin t * x.val 0 + Real.cos t * x.val 1)^2 + (x.val 2)^2 =
      (x.val 0)^2 + (x.val 1)^2 + (x.val 2)^2
    nlinarith only [Real.sin_sq_add_cos_sq t,
      congrArg (fun r : ℝ ↦ r * ((x.val 0) ^ 2 + (x.val 1) ^ 2))
        (Real.sin_sq_add_cos_sq t)]⟩

@[simp] theorem rotationOrbit_zero (x : Sphere) : rotationOrbit x 0 = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [rotationOrbit]

/-- The globally defined momentum: a covector applied to the velocity of
its base point under the axial rotation, including at the two poles. -/
def angularMomentum (p : Phase) : ℝ :=
  p.snd (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model) (rotationOrbit p.proj) 0 (show ℝ from 1))

theorem angularMomentum_eq_zero_of_on_axis (p : Phase)
    (hx : p.proj.val 0 = 0) (hy : p.proj.val 1 = 0) :
    angularMomentum p = 0 := by
  have horbit : rotationOrbit p.proj = fun _ : ℝ ↦ p.proj := by
    funext t
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [rotationOrbit, hx, hy]
  rw [angularMomentum, horbit, mfderiv_const]
  simp

/-- Round energy on the actual cotangent bundle: `v` is the vector dual
to the covector for the round metric, read by differentiating the sphere
inclusion into Euclidean space. The last coordinate is the potential. -/
def IsRoundEnergy (H : Phase → ℝ) : Prop :=
  ∀ p : Phase, ∃ v : TangentSpace 𝓘(ℝ, Model) p.proj,
    let di := mfderiv 𝓘(ℝ, Model) 𝓘(ℝ, Ambient) (fun x : Sphere ↦ x.val) p.proj
    (∀ w : TangentSpace 𝓘(ℝ, Model) p.proj,
      p.snd w = @inner ℝ Ambient _ (di v) (di w)) ∧
    H p = ‖(show Ambient from di v)‖ ^ 2 / 2 + p.proj.val 2

/-- The source asserts complete integrability. This proposition ties
that assertion to the round spherical-pendulum energy and to the
canonical form on the literal cotangent bundle. It neither assumes nor
proves conservation or independence of angular momentum. -/
def sphericalPendulumIntegrableStatement : Prop :=
  ∃ S : HamiltonianSystem (CotangentModel Model) Phase,
    S.symplectic.form = canonicalCotangentForm ∧
    IsRoundEnergy S.hamiltonian ∧ S.IsCompletelyIntegrable

/-- The specific momentum witness for the textbook's integrability
argument. In particular the open dense condition is a conclusion
required of the witness, not a hypothesis of the proposition. -/
def sphericalPendulumMomentumWitnessStatement : Prop :=
  ∃ S : HamiltonianSystem (CotangentModel Model) Phase,
    S.symplectic.form = canonicalCotangentForm ∧
    IsRoundEnergy S.hamiltonian ∧
    ContMDiff 𝓘(ℝ, CotangentModel Model) 𝓘(ℝ, ℝ) ∞ angularMomentum ∧
    poissonBracket S.symplectic angularMomentum S.hamiltonian = 0 ∧
    ∃ U : Set Phase, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
      LinearIndependent ℝ
        (fun i : Fin 2 ↦ (show CotangentModel Model →ₗ[ℝ] ℝ from
          (mfderiv 𝓘(ℝ, CotangentModel Model) 𝓘(ℝ, ℝ)
            (![S.hamiltonian, angularMomentum] i) p).toLinearMap))

#print axioms sphericalPendulumMomentumWitnessStatement
#print axioms rotationOrbit
#print axioms rotationOrbit_zero
#print axioms angularMomentum
#print axioms angularMomentum_eq_zero_of_on_axis
#print axioms IsRoundEnergy
#print axioms sphericalPendulumIntegrableStatement
end CannasHarness.Smooth.Ch18Pendulum
