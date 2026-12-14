import CannasHarness.Chapter19ActualFiniteParticleNewtonEL
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Literal positive-mass finite-particle Legendre diffeomorphism
for §19.2 p122 b003–004 and §20.3 p131 b001–002. The source is
the actual tangent bundle, the target the actual Hom cotangent bundle,
and the fiber map the actual vertical derivative of the printed L. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section

open Function Bundle
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Chapter19ActualParticleLegendre
open Chapter19ActualFiniteParticleNewtonEL

abbrev ConfigDual (n : ℕ) := Configuration n →L[ℝ] ℝ
local notation "IB" n => 𝓘(ℝ,Configuration n)
local notation "ID" n => 𝓘(ℝ,ConfigDual n)
local notation "IR" => 𝓘(ℝ,ℝ)
abbrev ParticleTangent (n : ℕ) := TangentBundle (IB n) (Configuration n)
abbrev ParticleCotFiber (n : ℕ) (x : Configuration n) :=
  TangentSpace (IB n) x →L[ℝ] Bundle.Trivial (Configuration n) ℝ x
abbrev ParticleCotangent (n : ℕ) := Bundle.TotalSpace (ConfigDual n) (ParticleCotFiber n)
local notation "IT" n => ModelWithCorners.tangent (IB n)
local notation "IC" n => ModelWithCorners.prod (IB n) (ID n)
local notation "IP" n => 𝓘(ℝ,Configuration n × ConfigDual n)

def actualParticleMassScale {n : ℕ} (m : Fin n → ℝ) :
    Configuration n →L[ℝ] Configuration n :=
  (({ toFun := fun u =>
        WithLp.toLp 2 (fun p : Fin n × Fin 3 => m p.1 * u p)
      map_add' := by intro x y; ext p; exact mul_add _ _ _
      map_smul' := by
        intro t x
        ext p
        change m p.1 * (t * x p) = t * (m p.1 * x p)
        ring } : Configuration n →ₗ[ℝ] Configuration n)).toContinuousLinearMap

theorem actualParticleMassScale_apply {n : ℕ} (m : Fin n → ℝ)
    (v : Configuration n) (p : Fin n × Fin 3) :
    actualParticleMassScale m v p = m p.1 * v p := rfl

private theorem massScale_inverse_left {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (v : Configuration n) :
    actualParticleMassScale (fun i => (m i)⁻¹) (actualParticleMassScale m v) = v := by
  ext p
  rw [actualParticleMassScale_apply,actualParticleMassScale_apply,
    ← mul_assoc,inv_mul_cancel₀ (ne_of_gt (hm p.1)),one_mul]

private theorem massScale_inverse_right {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (v : Configuration n) :
    actualParticleMassScale m (actualParticleMassScale (fun i => (m i)⁻¹) v) = v := by
  ext p
  rw [actualParticleMassScale_apply,actualParticleMassScale_apply,
    ← mul_assoc,mul_inv_cancel₀ (ne_of_gt (hm p.1)),one_mul]

def actualParticleRieszInverse (n : ℕ) : ConfigDual n →L[ℝ] Configuration n :=
  (({ toFun := fun p => WithLp.toLp 2
        (fun j => p (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ j))
      map_add' := by intro x y; ext p; rfl
      map_smul' := by intro t x; ext p; rfl } :
    ConfigDual n →ₗ[ℝ] Configuration n)).toContinuousLinearMap

private theorem inverseRiesz_left {n : ℕ} (v : Configuration n) :
    actualParticleRieszInverse n (innerSL ℝ v) = v := by
  ext p
  exact EuclideanSpace.inner_basisFun_real (Fin n × Fin 3) v p

private theorem inverseRiesz_right {n : ℕ} (p : ConfigDual n) :
    innerSL ℝ (actualParticleRieszInverse n p) = p := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ).toBasis.ext
  intro k
  change inner ℝ (actualParticleRieszInverse n p)
      (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ k) =
    p (EuclideanSpace.basisFun (Fin n × Fin 3) ℝ k)
  rw [EuclideanSpace.inner_basisFun_real]
  rfl

def actualParticleMassDual {n : ℕ} (m : Fin n → ℝ) :
    Configuration n →L[ℝ] ConfigDual n := (innerSL ℝ).comp (actualParticleMassScale m)

def actualParticleMassDualInverse {n : ℕ} (m : Fin n → ℝ) :
    ConfigDual n →L[ℝ] Configuration n :=
  (actualParticleMassScale (fun i => (m i)⁻¹)).comp (actualParticleRieszInverse n)

theorem actualMassDual_left_inv {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    LeftInverse (actualParticleMassDualInverse m) (actualParticleMassDual m) := by
  intro v
  change actualParticleMassScale (fun i => (m i)⁻¹)
    (actualParticleRieszInverse n (innerSL ℝ (actualParticleMassScale m v))) = v
  rw [inverseRiesz_left,massScale_inverse_left m hm]

theorem actualMassDual_right_inv {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    RightInverse (actualParticleMassDualInverse m) (actualParticleMassDual m) := by
  intro p
  change innerSL ℝ (actualParticleMassScale m (actualParticleMassScale (fun i => (m i)⁻¹)
    (actualParticleRieszInverse n p))) = p
  rw [massScale_inverse_right m hm,inverseRiesz_right]

def actualParticleMassDualEquiv {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    Configuration n ≃L[ℝ] ConfigDual n :=
  ContinuousLinearEquiv.equivOfInverse (actualParticleMassDual m) (actualParticleMassDualInverse m)
    (actualMassDual_left_inv m hm) (actualMassDual_right_inv m hm)

/-- Literal block expression of the original full configuration
momentum; agreement with #635 uses the actual finite Cartesian index. -/
theorem actualParticleMassDual_eval {n : ℕ} (m : Fin n → ℝ) (v u : Configuration n) :
    actualParticleMassDual m v u =
      ∑ i, m i * inner ℝ (particleRead i v) (particleRead i u) := by
  change inner ℝ (actualParticleMassScale m v) u = _
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,
    actualParticleMassScale_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change m i * v (i,k) * u (i,k) = m i * (v (i,k) * u (i,k))
  ring

def particleCotPack {n : ℕ} (q : Configuration n × ConfigDual n) : ParticleCotangent n :=
  ⟨q.1,q.2⟩

def particleCotCoords {n : ℕ} (q : ParticleCotangent n) : Configuration n × ConfigDual n :=
  (q.proj,q.snd)

private theorem particleCotChart_exact {n : ℕ} (x : Configuration n) (q : ParticleCotangent n) :
    trivializationAt (ConfigDual n) (ParticleCotFiber n) x q = particleCotCoords q := by
  rw [hom_trivializationAt_apply]
  apply Prod.ext
  · rfl
  · change ContinuousLinearMap.inCoordinates (Configuration n) (TangentSpace (IB n)) ℝ
      (Bundle.Trivial (Configuration n) ℝ) x q.proj x q.proj q.snd = _
    rw [ContinuousLinearMap.inCoordinates,TangentBundle.symmL_model_space]
    change ((Bundle.Trivial.trivialization (Configuration n) ℝ).continuousLinearMapAt ℝ q.proj).comp
      (q.snd.comp (ContinuousLinearMap.id ℝ (Configuration n))) = _
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization,ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
    rfl

theorem particleCotPack_smooth (n : ℕ) :
    ContMDiff (IP n) (IC n) ∞ (@particleCotPack n) := by
  intro v
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · exact contDiff_fst.contMDiff.contMDiffAt
  · have h (t : Configuration n × ConfigDual n) :
        (trivializationAt (ConfigDual n) (ParticleCotFiber n)
          (particleCotPack v).proj (particleCotPack t)).2 = t.2 :=
      congrArg Prod.snd (particleCotChart_exact (particleCotPack v).proj (particleCotPack t))
    simp only [h]
    exact contDiff_snd.contMDiff.contMDiffAt

theorem particleCotCoords_smooth (n : ℕ) :
    ContMDiff (IC n) (IP n) ∞ (@particleCotCoords n) := by
  intro q
  obtain ⟨h₁,h₂⟩ := Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (IC n) (IC n) ∞ id q)
  have h (p : ParticleCotangent n) :
      (trivializationAt (ConfigDual n) (ParticleCotFiber n) q.proj p).2 =
        (particleCotCoords p).2 := congrArg Prod.snd (particleCotChart_exact q.proj p)
  simp only [id_eq,h] at h₂
  exact h₁.prodMk_space h₂

def actualParticleLegendre {n : ℕ} (m : Fin n → ℝ) (q : ParticleTangent n) :
    ParticleCotangent n := particleCotPack (q.proj,actualParticleMassDual m q.snd)

def actualParticleLegendreInverse {n : ℕ} (m : Fin n → ℝ) (q : ParticleCotangent n) :
    ParticleTangent n := ⟨q.proj,actualParticleMassDualInverse m q.snd⟩

private theorem particleLegendre_smooth {n : ℕ} (m : Fin n → ℝ) :
    ContMDiff (IT n) (IC n) ∞ (actualParticleLegendre m) := by
  have hx : ContMDiff (IT n) (IB n) ∞ (fun q : ParticleTangent n => q.proj) :=
    Bundle.contMDiff_proj (TangentSpace (IB n))
  have hv : ContMDiff (IT n) (IB n) ∞ (fun q : ParticleTangent n => q.snd) :=
    contMDiff_snd_tangentBundle_modelSpace (Configuration n) (IB n)
  have hp : ContMDiff (IT n) (ID n) ∞
      (fun q : ParticleTangent n => actualParticleMassDual m q.snd) :=
    (actualParticleMassDual m).contDiff.contMDiff.comp hv
  exact (particleCotPack_smooth n).comp (hx.prodMk_space hp)

private theorem particleLegendreInverse_smooth {n : ℕ} (m : Fin n → ℝ) :
    ContMDiff (IC n) (IT n) ∞ (actualParticleLegendreInverse m) := by
  have hbase : ContMDiff (IC n) (IB n) ∞ (fun q : ParticleCotangent n => q.proj) :=
    contDiff_fst.contMDiff.comp (particleCotCoords_smooth n)
  have hξ : ContMDiff (IC n) (ID n) ∞
      (fun q : ParticleCotangent n => (particleCotCoords q).2) :=
    contDiff_snd.contMDiff.comp (particleCotCoords_smooth n)
  have hvel : ContMDiff (IC n) (IB n) ∞
      (fun q : ParticleCotangent n => actualParticleMassDualInverse m q.snd) :=
    (actualParticleMassDualInverse m).contDiff.contMDiff.comp hξ
  intro q
  apply Bundle.contMDiffAt_totalSpace.mpr
  constructor
  · exact hbase.contMDiffAt
  · have h (p : ParticleCotangent n) :
        (trivializationAt (Configuration n) (TangentSpace (IB n))
          (actualParticleLegendreInverse m q).proj (actualParticleLegendreInverse m p)).2 =
          actualParticleMassDualInverse m p.snd := by
      rw [trivializationAt_model_space_apply]
      rfl
    simp only [h]
    exact hvel.contMDiffAt

def actualPositiveParticleLegendreDiffeomorph {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) : ParticleTangent n ≃ₘ⟮IT n,IC n⟯ ParticleCotangent n where
  toFun := actualParticleLegendre m
  invFun := actualParticleLegendreInverse m
  left_inv q := by
    change (⟨q.proj,actualParticleMassDualInverse m (actualParticleMassDual m q.snd)⟩ :
      ParticleTangent n) = q
    exact congrArg (fun v : Configuration n => (⟨q.proj,v⟩ : ParticleTangent n))
      (actualMassDual_left_inv m hm q.snd)
  right_inv q := by
    change (⟨q.proj,actualParticleMassDual m (actualParticleMassDualInverse m q.snd)⟩ :
      ParticleCotangent n) = q
    exact congrArg (fun p : ConfigDual n => (⟨q.proj,p⟩ : ParticleCotangent n))
      (actualMassDual_right_inv m hm q.snd)
  contMDiff_toFun := particleLegendre_smooth m
  contMDiff_invFun := particleLegendreInverse_smooth m

/-- Actual vertical native mfderiv of the literal printed L agrees
as an entire covector with the original fiber of the diffeomorphism. -/
theorem actualParticleLegendre_fiber_derivative {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (q : ParticleTangent n) :
    (mfderiv (IB n) IR (actualParticleLagrangian m V q.proj) q.snd :
      Configuration n →L[ℝ] ℝ) = actualParticleMassDual m q.snd := by
  let v : Configuration n := q.snd
  let x : Configuration n := q.proj
  have he : actualParticleLagrangian m V x = fun w => actualParticleKinetic m w - V x := rfl
  change (mfderiv (IB n) IR (actualParticleLagrangian m V x) v :
    Configuration n →L[ℝ] ℝ) = actualParticleMassDual m v
  rw [mfderiv_eq_fderiv,he,((actualParticleKinetic_hasFDerivAt m v).sub_const (V x)).fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change (∑ i, (actualParticleMomentumLinear m i v).comp (particleRead i)) u =
    actualParticleMassDual m v u
  rw [actualParticleMassDual_eval]
  simp only [_root_.sum_apply,ContinuousLinearMap.comp_apply]
  rfl

#print axioms actualMassDual_left_inv
#print axioms actualMassDual_right_inv
#print axioms actualParticleMassDual_eval
#print axioms actualPositiveParticleLegendreDiffeomorph
#print axioms actualParticleLegendre_fiber_derivative
end CannasHarness.Chapter19ActualParticleLegendre
