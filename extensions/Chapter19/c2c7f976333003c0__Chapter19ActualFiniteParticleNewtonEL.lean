import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Cannas da Silva §19.2, PDF 122 b003–004. The configuration is
the actual finite Euclidean space with (particle, Cartesian) indices.
We differentiate the printed mass-weighted kinetic summand and obtain
Newton's block equations from the true fiber/base derivatives of T−V.
There is no assertion about existence or minimization of the action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
noncomputable section

open Function Set
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter19ActualFiniteParticleNewtonEL

abbrev Body := EuclideanSpace ℝ (Fin 3)
abbrev Configuration (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)
abbrev BodyDual := Body →L[ℝ] ℝ
local notation "IR" => 𝓘(ℝ,ℝ)

def particleRead {n : ℕ} (i : Fin n) : Configuration n →L[ℝ] Body :=
  (({ toFun := fun x => WithLp.toLp 2 (fun k : Fin 3 => x (i,k))
      map_add' := by intro x y; ext k; rfl
      map_smul' := by intro c x; ext k; rfl } :
    Configuration n →ₗ[ℝ] Body)).toContinuousLinearMap

def particleInsert {n : ℕ} (i : Fin n) : Body →L[ℝ] Configuration n :=
  (({ toFun := fun u => WithLp.toLp 2 (fun p : Fin n × Fin 3 =>
        if p.1 = i then u p.2 else 0)
      map_add' := by
        intro u v
        ext p
        change (if p.1 = i then u p.2 + v p.2 else 0) =
          (if p.1 = i then u p.2 else 0) + (if p.1 = i then v p.2 else 0)
        by_cases h : p.1 = i <;> simp [h]
      map_smul' := by
        intro c u
        ext p
        change (if p.1 = i then c * u p.2 else 0) = c * (if p.1 = i then u p.2 else 0)
        by_cases h : p.1 = i <;> simp [h] } :
    Body →ₗ[ℝ] Configuration n)).toContinuousLinearMap

theorem particleRead_insert {n : ℕ} (i j : Fin n) (u : Body) :
    particleRead i (particleInsert j u) = if i=j then u else 0 := by
  ext k
  by_cases h : i=j
  · rw [if_pos h]
    change (if i=j then u k else 0) = u k
    rw [if_pos h]
  · rw [if_neg h]
    change (if i=j then u k else 0) = 0
    rw [if_neg h]

def actualParticleKinetic {n : ℕ} (m : Fin n → ℝ) (v : Configuration n) : ℝ :=
  ∑ i, (m i / 2) * ‖particleRead i v‖ ^ 2

def actualParticleLagrangian {n : ℕ} (m : Fin n → ℝ) (V : Configuration n → ℝ)
    (x v : Configuration n) : ℝ := actualParticleKinetic m v - V x

def actualParticleMomentumLinear {n : ℕ} (m : Fin n → ℝ) (i : Fin n) :
    Configuration n →L[ℝ] BodyDual := (m i) • (innerSL ℝ).comp (particleRead i)

private def kineticDifferential {n : ℕ} (m : Fin n → ℝ) (v : Configuration n) :
    Configuration n →L[ℝ] ℝ :=
  ∑ i, (actualParticleMomentumLinear m i v).comp (particleRead i)

private theorem kineticTerm_hasFDerivAt {n : ℕ} (m : Fin n → ℝ)
    (i : Fin n) (v : Configuration n) :
    HasFDerivAt (fun w : Configuration n => (m i / 2) * ‖particleRead i w‖ ^ 2)
      ((actualParticleMomentumLinear m i v).comp (particleRead i)) v := by
  let R := particleRead i
  let E : Configuration n →L[ℝ] BodyDual := (innerSL ℝ).comp R
  have h := (E.hasFDerivAt.clm_apply (x := v) R.hasFDerivAt).const_mul (m i / 2)
  have he : (fun w : Configuration n => (m i / 2) * ‖particleRead i w‖ ^ 2) =
      fun w => (m i / 2) * E w (R w) := by
    funext w
    change (m i / 2) * ‖R w‖ ^ 2 = (m i / 2) * inner ℝ (R w) (R w)
    rw [real_inner_self_eq_norm_sq]
  rw [he]
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change (m i / 2) * (inner ℝ (R v) (R u) + inner ℝ (R u) (R v)) =
    m i * inner ℝ (R v) (R u)
  rw [real_inner_comm (R v) (R u)]
  ring

theorem actualParticleKinetic_hasFDerivAt {n : ℕ} (m : Fin n → ℝ) (v : Configuration n) :
    HasFDerivAt (actualParticleKinetic m) (kineticDifferential m v) v := by
  exact HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => kineticTerm_hasFDerivAt m i v)

private theorem kineticDifferential_on_block {n : ℕ} (m : Fin n → ℝ)
    (i : Fin n) (v : Configuration n) :
    (kineticDifferential m v).comp (particleInsert i) = actualParticleMomentumLinear m i v := by
  classical
  apply ContinuousLinearMap.ext
  intro u
  change (∑ j, (actualParticleMomentumLinear m j v).comp (particleRead j))
    (particleInsert i u) = _
  simp only [_root_.sum_apply,ContinuousLinearMap.comp_apply,particleRead_insert]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg hj,map_zero]
  · simp

/-- The actual native fiber derivative on the i-th physical
velocity direction, with no promise of a minimising path. -/
def actualParticleVelocityPartial {n : ℕ} (m : Fin n → ℝ) (V : Configuration n → ℝ)
    (x v : Configuration n) (i : Fin n) : BodyDual :=
  let D : Configuration n →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ,Configuration n) IR (actualParticleLagrangian m V x) v
  D.comp (particleInsert i)

/-- Actual base partial of T−V in the same Cartesian block. -/
def actualParticlePositionPartial {n : ℕ} (m : Fin n → ℝ) (V : Configuration n → ℝ)
    (x v : Configuration n) (i : Fin n) : BodyDual :=
  let D : Configuration n →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ,Configuration n) IR (fun y => actualParticleLagrangian m V y v) x
  D.comp (particleInsert i)

def actualParticlePotentialPartial {n : ℕ} (V : Configuration n → ℝ)
    (x : Configuration n) (i : Fin n) : BodyDual :=
  (fderiv ℝ V x).comp (particleInsert i)

theorem actualParticleVelocityPartial_exact {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : Configuration n) (i : Fin n) :
    actualParticleVelocityPartial m V x v i = actualParticleMomentumLinear m i v := by
  let D : Configuration n →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ,Configuration n) IR (actualParticleLagrangian m V x) v
  have hD : D = kineticDifferential m v := by
    change (mfderiv 𝓘(ℝ,Configuration n) IR (actualParticleLagrangian m V x) v :
      Configuration n →L[ℝ] ℝ) = kineticDifferential m v
    rw [mfderiv_eq_fderiv]
    exact ((actualParticleKinetic_hasFDerivAt m v).sub_const (V x)).fderiv
  change D.comp (particleInsert i) = _
  rw [hD,kineticDifferential_on_block]

theorem actualParticlePositionPartial_exact {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : Configuration n) (i : Fin n)
    (hV : DifferentiableAt ℝ V x) :
    actualParticlePositionPartial m V x v i = -actualParticlePotentialPartial V x i := by
  let D : Configuration n →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ,Configuration n) IR (fun y => actualParticleLagrangian m V y v) x
  have hD : D = -fderiv ℝ V x := by
    change (mfderiv 𝓘(ℝ,Configuration n) IR (fun y => actualParticleLagrangian m V y v) x :
      Configuration n →L[ℝ] ℝ) = -fderiv ℝ V x
    rw [mfderiv_eq_fderiv]
    exact (hV.hasFDerivAt.const_sub (actualParticleKinetic m v)).fderiv
  change D.comp (particleInsert i) = _
  rw [hD,actualParticlePotentialPartial]
  rfl

private def blockRiesz (L : BodyDual) : Body :=
  WithLp.toLp 2 (fun k => L (EuclideanSpace.basisFun (Fin 3) ℝ k))

private theorem blockRiesz_dual (L : BodyDual) : innerSL ℝ (blockRiesz L) = L := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro k
  change inner ℝ (blockRiesz L) (EuclideanSpace.basisFun (Fin 3) ℝ k) =
    L (EuclideanSpace.basisFun (Fin 3) ℝ k)
  rw [EuclideanSpace.inner_basisFun_real]
  rfl

private theorem blockDual_injective : Injective (innerSL ℝ : Body →L[ℝ] BodyDual) := by
  intro u v huv
  apply sub_eq_zero.mp
  have e : (innerSL ℝ : Body →L[ℝ] BodyDual) (u-v) = 0 := by
    rw [map_sub,huv,sub_self]
  have h := DFunLike.congr_fun e (u-v)
  exact inner_self_eq_zero.mp h

def actualParticlePotentialGradient {n : ℕ} (V : Configuration n → ℝ)
    (x : Configuration n) (i : Fin n) : Body :=
  blockRiesz (actualParticlePotentialPartial V x i)

theorem actualParticlePotentialGradient_dual {n : ℕ} (V : Configuration n → ℝ)
    (x : Configuration n) (i : Fin n) :
    innerSL ℝ (actualParticlePotentialGradient V x i) = actualParticlePotentialPartial V x i :=
  blockRiesz_dual _

theorem actualParticleVelocityAlong_derivative {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : ℝ → Configuration n)
    (s : Set ℝ) (t : ℝ) (a : Configuration n) (i : Fin n)
    (ha : HasDerivWithinAt v a s t) :
    HasDerivWithinAt (fun r => actualParticleVelocityPartial m V (x r) (v r) i)
      (actualParticleMomentumLinear m i a) s t := by
  have he : (fun r => actualParticleVelocityPartial m V (x r) (v r) i) =
      actualParticleMomentumLinear m i ∘ v :=
    funext (fun r => actualParticleVelocityPartial_exact m V (x r) (v r) i)
  rw [he]
  exact (actualParticleMomentumLinear m i).hasFDerivAt.comp_hasDerivWithinAt t ha

/-- Literal second derivative of the i-th Cartesian block along a
supplied path with its actual within-clock first derivative. -/
theorem actualParticleBlockSecondDerivative {n : ℕ} (x v : ℝ → Configuration n)
    (s : Set ℝ) (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r)
    (ha : HasDerivWithinAt v a s t) (i : Fin n) :
    derivWithin (derivWithin (fun r => particleRead i (x r)) s) s t = particleRead i a := by
  let R := particleRead i
  have hc : ∀ r ∈ s,
      derivWithin (fun z => R (x z)) s r = R (v r) := by
    intro r hr
    exact (R.hasFDerivAt.comp_hasDerivWithinAt r (hx r hr)).derivWithin (hu r hr)
  exact ((R.hasFDerivAt.comp_hasDerivWithinAt t ha).congr_of_mem hc ht).derivWithin (hu t ht)

/-- True Newton--Euler--Lagrange equivalence at a supplied time of
the actual path, on the specified clock (e.g. the book's interval).
The acceleration is the derivative of the path's actual clock
velocity, never an unrelated formal vector. -/
theorem actualParticleNewton_iff_EulerLagrange {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (x v : ℝ → Configuration n) (s : Set ℝ)
    (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hV : DifferentiableAt ℝ V (x t))
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r) (ha : HasDerivWithinAt v a s t) :
    (∀ i : Fin n,
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticlePositionPartial m V (x t) (derivWithin x s t) i) ↔
    (∀ i : Fin n, m i • derivWithin (derivWithin (fun r => particleRead i (x r)) s) s t =
        -actualParticlePotentialGradient V (x t) i) := by
  have hmomentum (i : Fin n) :
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticleMomentumLinear m i a := by
    have H := actualParticleVelocityAlong_derivative m V x v s t a i ha
    have E (r : ℝ) (hr : r ∈ s) :
        actualParticleVelocityPartial m V (x r) (derivWithin x s r) i =
          actualParticleVelocityPartial m V (x r) (v r) i := by
      rw [(hx r hr).derivWithin (hu r hr)]
    exact (H.congr_of_mem E ht).derivWithin (hu t ht)
  have eqi (i : Fin n) : actualParticleMomentumLinear m i a =
        -actualParticlePotentialPartial V (x t) i ↔
      m i • particleRead i a = -actualParticlePotentialGradient V (x t) i := by
    let R : Body →L[ℝ] BodyDual := innerSL ℝ
    have hL : R (m i • particleRead i a) = actualParticleMomentumLinear m i a := by
      rw [map_smul]
      rfl
    have hR : R (-actualParticlePotentialGradient V (x t) i) =
        -actualParticlePotentialPartial V (x t) i := by
      rw [map_neg]
      exact congrArg Neg.neg (actualParticlePotentialGradient_dual V (x t) i)
    rw [← hL,← hR]
    exact blockDual_injective.eq_iff
  constructor
  · intro h i
    have he := h i
    rw [hmomentum i,actualParticlePositionPartial_exact m V _ _ i hV] at he
    rw [actualParticleBlockSecondDerivative x v s t a hu ht hx ha i]
    exact (eqi i).mp he
  · intro h i
    rw [hmomentum i,actualParticlePositionPartial_exact m V _ _ i hV]
    exact (eqi i).mpr ((actualParticleBlockSecondDerivative x v s t a hu ht hx ha i) ▸ h i)

/-- Positive masses give exactly the printed block acceleration
law after legitimate scalar division. -/
theorem actualPositiveParticleAcceleration {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (x a : Configuration n) (i : Fin n) :
    m i • particleRead i a = -actualParticlePotentialGradient V x i ↔
      particleRead i a = -(m i)⁻¹ • actualParticlePotentialGradient V x i := by
  have h := ne_of_gt (hm i)
  constructor
  · intro e
    have he := congrArg (fun u : Body => (m i)⁻¹ • u) e
    rwa [smul_smul,inv_mul_cancel₀ h,one_smul,smul_neg,← neg_smul] at he
  · intro e
    rw [e,smul_smul,mul_neg,mul_inv_cancel₀ h,neg_smul,one_smul]

#print axioms particleRead_insert
#print axioms actualParticleKinetic_hasFDerivAt
#print axioms actualParticleVelocityPartial_exact
#print axioms actualParticlePositionPartial_exact
#print axioms actualParticleBlockSecondDerivative
#print axioms actualParticleNewton_iff_EulerLagrange
#print axioms actualPositiveParticleAcceleration
end CannasHarness.Chapter19ActualFiniteParticleNewtonEL
