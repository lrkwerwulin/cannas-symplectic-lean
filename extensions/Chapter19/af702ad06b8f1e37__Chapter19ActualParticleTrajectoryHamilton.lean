import CannasHarness.Chapter19ActualParticleHamiltonian

/-! Theorem 20.10 on the actual finite positive-mass particle model
of §19.2. A given path with its genuine derivatives on a specified
clock is equivalent to its actual native Legendre image satisfying
the canonical Hamilton equation on that same clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
noncomputable section

open Function Set Bundle
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter19ActualParticleTrajectoryHamilton
open Chapter19ActualFiniteParticleNewtonEL Chapter19ActualParticleLegendre
  Chapter19ActualParticleHamiltonian

local notation "IC" n => ModelWithCorners.prod 𝓘(ℝ,Configuration n) 𝓘(ℝ,ConfigDual n)
local notation "IP" n => 𝓘(ℝ,Phase n)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualParticleLegendrePath {n : ℕ} (m : Fin n → ℝ) (x v : ℝ → Configuration n)
    (t : ℝ) : ParticleCotangent n :=
  actualParticleLegendre m (⟨x t,v t⟩ : ParticleTangent n)

theorem actualParticleLegendrePath_hasMFDerivWithinAt {n : ℕ} (m : Fin n → ℝ)
    (x v : ℝ → Configuration n) (s : Set ℝ) (t : ℝ) (a : Configuration n)
    (hx : HasDerivWithinAt x (v t) s t) (ha : HasDerivWithinAt v a s t) :
    HasMFDerivWithinAt IR (IC n) (actualParticleLegendrePath m x v) s t
      (ContinuousLinearMap.toSpanSingleton ℝ ((v t,actualParticleMassDual m a) : Phase n)) := by
  let M := actualParticleMassDual m
  let c : ℝ → Phase n := fun r => (x r,M (v r))
  let A := ContinuousLinearMap.toSpanSingleton ℝ (v t)
  let B := ContinuousLinearMap.toSpanSingleton ℝ (M a)
  have hv : HasDerivWithinAt (M ∘ v) (M a) s t :=
    M.hasFDerivAt.comp_hasDerivWithinAt t ha
  have hF : HasFDerivWithinAt c (A.prod B) s t :=
    hx.hasFDerivWithinAt.prodMk hv.hasFDerivWithinAt
  have hd : HasMFDerivWithinAt IR (IP n) c s t (A.prod B) := hF.hasMFDerivWithinAt
  have hPack : HasMFDerivAt (IP n) (IC n) particleCotPack (c t)
      (ContinuousLinearMap.id ℝ (Phase n)) := by
    have hh := (particleCotPack_smooth n (c t)).mdifferentiableAt (by simp)
    exact (particleNativeCotPack_mfderiv (c t)) ▸ hh.hasMFDerivAt
  have hg := hPack.comp_hasMFDerivWithinAt t hd
  have hL : (ContinuousLinearMap.id ℝ (Phase n)).comp (A.prod B) =
      ContinuousLinearMap.toSpanSingleton ℝ ((v t,M a) : Phase n) := by
    rw [ContinuousLinearMap.id_comp]
    apply ContinuousLinearMap.ext
    intro r
    rfl
  exact hg.congr_mfderiv hL

theorem actualParticleLegendrePath_native_velocity {n : ℕ} (m : Fin n → ℝ)
    (x v : ℝ → Configuration n) (s : Set ℝ) (t : ℝ) (a : Configuration n)
    (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hx : HasDerivWithinAt x (v t) s t) (ha : HasDerivWithinAt v a s t) :
    (mfderivWithin IR (IC n) (actualParticleLegendrePath m x v) s t (1 : ℝ) : Phase n) =
      (v t,actualParticleMassDual m a) := by
  have h := (actualParticleLegendrePath_hasMFDerivWithinAt m x v s t a hx ha).mfderivWithin
    ((hu t ht).uniqueMDiffWithinAt)
  exact (DFunLike.congr_fun h (1 : ℝ)).trans (one_smul ℝ _)

private theorem nativeLegendreAt_HamiltonField {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (x v : ℝ → Configuration n) (t : ℝ) :
    actualParticleHamiltonField m V (actualParticleLegendrePath m x v t) =
      (v t,-fderiv ℝ V (x t)) := by
  change (actualParticleMassDualInverse m (actualParticleMassDual m (v t)),
    -fderiv ℝ V (x t)) = _
  rw [actualMassDual_left_inv m hm]

/-- A continuous covector of the true configuration is determined by
its restrictions to every original Cartesian particle block. -/
theorem actualParticleCartesian_decomposition {n : ℕ} (u : Configuration n) :
    (∑ i : Fin n, particleInsert i (particleRead i u)) = u := by
  classical
  let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Fin 3 => ℝ)
  apply C.injective
  rw [map_sum]
  funext j
  let E : (Fin n × Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  change E (∑ i : Fin n, C (particleInsert i (particleRead i u))) = E (C u)
  rw [map_sum]
  change (∑ i : Fin n, if j.1=i then u (i,j.2) else 0) = u j
  rw [Finset.sum_eq_single j.1]
  · rw [if_pos rfl]
  · intro i _ hij
    rw [if_neg (Ne.symm hij)]
  · simp

private theorem particleCovectors_eq_of_blocks {n : ℕ} {P Q : ConfigDual n}
    (h : ∀ i : Fin n, P.comp (particleInsert i) = Q.comp (particleInsert i)) : P = Q := by
  apply ContinuousLinearMap.ext
  intro u
  rw [← actualParticleCartesian_decomposition u,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact DFunLike.congr_fun (h i) (particleRead i u)

theorem actualParticleMassDual_on_block {n : ℕ} (m : Fin n → ℝ)
    (u : Configuration n) (i : Fin n) :
    (actualParticleMassDual m u).comp (particleInsert i) = actualParticleMomentumLinear m i u := by
  classical
  apply ContinuousLinearMap.ext
  intro w
  change actualParticleMassDual m u (particleInsert i w) =
    m i * inner ℝ (particleRead i u) w
  rw [actualParticleMassDual_eval]
  simp only [particleRead_insert]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg hj,inner_zero_right,mul_zero]
  · simp

/-- Native Hamilton equation and true block Euler–Lagrange equation
on the identical clock and supplied original path, no solving or
extending the path. -/
theorem actualParticleEulerLagrange_iff_nativeHamilton {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (x v : ℝ → Configuration n)
    (s : Set ℝ) (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hV : DifferentiableAt ℝ V (x t))
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r) (ha : HasDerivWithinAt v a s t) :
    (∀ i : Fin n,
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticlePositionPartial m V (x t) (derivWithin x s t) i) ↔
    (mfderivWithin IR (IC n) (actualParticleLegendrePath m x v) s t (1 : ℝ) : Phase n) =
      actualParticleHamiltonField m V (actualParticleLegendrePath m x v t) := by
  have hmom (i : Fin n) :
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i) s t =
        actualParticleMomentumLinear m i a := by
    have H := actualParticleVelocityAlong_derivative m V x v s t a i ha
    have E (r : ℝ) (hr : r ∈ s) :
        actualParticleVelocityPartial m V (x r) (derivWithin x s r) i =
          actualParticleVelocityPartial m V (x r) (v r) i := by
      rw [(hx r hr).derivWithin (hu r hr)]
    exact (H.congr_of_mem E ht).derivWithin (hu t ht)
  have hp (i : Fin n) :
      actualParticlePositionPartial m V (x t) (derivWithin x s t) i =
        (-fderiv ℝ V (x t)).comp (particleInsert i) :=
    actualParticlePositionPartial_exact m V (x t) (derivWithin x s t) i hV
  rw [actualParticleLegendrePath_native_velocity m x v s t a hu ht (hx t ht) ha,
    nativeLegendreAt_HamiltonField m hm V x v t]
  constructor
  · intro h
    refine Prod.ext rfl ?_
    apply particleCovectors_eq_of_blocks
    intro i
    rw [actualParticleMassDual_on_block,← hmom i,← hp i]
    exact h i
  · intro h i
    have hP : actualParticleMassDual m a = -fderiv ℝ V (x t) := congrArg Prod.snd h
    rw [hmom i,hp i,← actualParticleMassDual_on_block,hP]

private theorem particleNativeCanonical_injective {n : ℕ} (q : ParticleCotangent n)
    (a b : Phase n) (h : ∀ u : Phase n,
      actualParticleCanonicalTwo q ![a,u] = actualParticleCanonicalTwo q ![b,u]) : a = b := by
  apply Prod.ext
  · let ξ : ConfigDual n := innerSL ℝ (a.1-b.1)
    have hx := h (0,ξ)
    rw [actualParticleCanonicalTwo_eval,actualParticleCanonicalTwo_eval] at hx
    change ξ a.1 - a.2 0 = ξ b.1 - b.2 0 at hx
    rw [map_zero,map_zero,sub_zero,sub_zero] at hx
    have hz : inner ℝ (a.1-b.1) (a.1-b.1) = 0 :=
      (map_sub ξ a.1 b.1).trans (sub_eq_zero.mpr hx)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  · apply ContinuousLinearMap.ext
    intro u
    have hx := h (u,0)
    rw [actualParticleCanonicalTwo_eval,actualParticleCanonicalTwo_eval] at hx
    change (0 : ConfigDual n) a.1 - a.2 u = (0 : ConfigDual n) b.1 - b.2 u at hx
    simpa only [_root_.zero_apply,zero_sub,neg_inj] using hx

theorem actualParticleEulerLagrange_iff_nativeCanonical {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (x v : ℝ → Configuration n)
    (s : Set ℝ) (t : ℝ) (a : Configuration n) (hu : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hV : DifferentiableAt ℝ V (x t))
    (hx : ∀ r ∈ s, HasDerivWithinAt x (v r) s r) (ha : HasDerivWithinAt v a s t) :
    (∀ i : Fin n,
      derivWithin (fun r => actualParticleVelocityPartial m V (x r) (derivWithin x s r) i)
        s t = actualParticlePositionPartial m V (x t) (derivWithin x s t) i) ↔
    (∀ u : Phase n,
      actualParticleCanonicalTwo (actualParticleLegendrePath m x v t)
        ![(mfderivWithin IR (IC n) (actualParticleLegendrePath m x v) s t (1 : ℝ) : Phase n),u] =
      mfderiv (IC n) IR (actualParticleHamiltonian m V) (actualParticleLegendrePath m x v t) u) := by
  rw [actualParticleEulerLagrange_iff_nativeHamilton m hm V x v s t a hu ht hV hx ha]
  let z := actualParticleLegendrePath m x v t
  let U : Phase n := mfderivWithin IR (IC n) (actualParticleLegendrePath m x v) s t (1 : ℝ)
  let H := actualParticleHamiltonField m V z
  have hC (u : Phase n) : actualParticleCanonicalTwo z ![H,u] =
      mfderiv (IC n) IR (actualParticleHamiltonian m V) z u :=
    actualParticleHamiltonField_contract m hm V z hV u
  constructor
  · intro h u
    change U = H at h
    change actualParticleCanonicalTwo z ![U,u] =
      mfderiv (IC n) IR (actualParticleHamiltonian m V) z u
    rw [h]
    exact hC u
  · intro h
    change U = H
    apply particleNativeCanonical_injective z U H
    intro u
    exact (h u).trans (hC u).symm

#print axioms actualParticleLegendrePath_hasMFDerivWithinAt
#print axioms actualParticleLegendrePath_native_velocity
#print axioms actualParticleCartesian_decomposition
#print axioms actualParticleEulerLagrange_iff_nativeHamilton
#print axioms actualParticleEulerLagrange_iff_nativeCanonical
end CannasHarness.Chapter19ActualParticleTrajectoryHamilton
