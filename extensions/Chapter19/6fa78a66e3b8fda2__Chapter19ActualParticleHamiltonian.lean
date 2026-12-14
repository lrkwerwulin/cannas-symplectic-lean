import CannasHarness.Chapter19ActualParticleLegendre
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The explicit positive-mass dual energy on the same original
finite-particle cotangent manifold. Its signed Hamilton equation
uses the literal exterior of the native tautological covector in
the true preferred charts. No trajectory existence or action
integral is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
noncomputable section

open Function Set Bundle
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Chapter19ActualParticleHamiltonian
open Chapter19ActualFiniteParticleNewtonEL Chapter19ActualParticleLegendre

abbrev Phase (n : ℕ) := Configuration n × ConfigDual n
abbrev PhaseOne (n : ℕ) := Phase n [⋀^Fin 1]→L[ℝ] ℝ
abbrev PhaseTwo (n : ℕ) := Phase n [⋀^Fin 2]→L[ℝ] ℝ
local notation "IB" n => 𝓘(ℝ,Configuration n)
local notation "ID" n => 𝓘(ℝ,ConfigDual n)
local notation "IC" n => ModelWithCorners.prod (IB n) (ID n)
local notation "IP" n => 𝓘(ℝ,Phase n)
local notation "IR" => 𝓘(ℝ,ℝ)

private theorem nativeCotTrivialization_exact {n : ℕ} (x : Configuration n)
    (q : ParticleCotangent n) :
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

theorem particleNativeCotExtChart {n : ℕ} (q p : ParticleCotangent n) :
    extChartAt (IC n) q p = particleCotCoords p := by
  rw [FiberBundle.extChartAt,PartialEquiv.trans_apply,PartialEquiv.prod_coe]
  change (extChartAt (IB n) q.proj
      (trivializationAt (ConfigDual n) (ParticleCotFiber n) q.proj p).1,
    (trivializationAt (ConfigDual n) (ParticleCotFiber n) q.proj p).2) = _
  rw [extChartAt_model_space_eq_id,nativeCotTrivialization_exact]
  rfl

private theorem particleNativeCotChart_source {n : ℕ} (q p : ParticleCotangent n) :
    p ∈ (extChartAt (IC n) q).source := by
  rw [extChartAt_source]
  simp [FiberBundle.chartedSpace_chartAt,mfld_simps,hom_trivializationAt_source,
    TangentBundle.trivializationAt_baseSet,Bundle.Trivial.fiberBundle_trivializationAt']

theorem particleNativeCotExtChart_inverse {n : ℕ} (p : ParticleCotangent n) :
    ((extChartAt (IC n) p).symm : Phase n → ParticleCotangent n) = particleCotPack := by
  funext z
  have h := (extChartAt (IC n) p).left_inv
    (x := particleCotPack z) (particleNativeCotChart_source p (particleCotPack z))
  rw [particleNativeCotExtChart] at h
  exact h

theorem particleNativeCotCoords_mfderiv {n : ℕ} (q : ParticleCotangent n) :
    mfderiv (IC n) (IP n) particleCotCoords q = ContinuousLinearMap.id ℝ (Phase n) := by
  have h : (extChartAt (IC n) q : ParticleCotangent n → Phase n) = particleCotCoords :=
    funext (particleNativeCotExtChart q)
  rw [← h]
  exact mfderiv_extChartAt_self

theorem particleNativeCotPack_mfderiv {n : ℕ} (z : Phase n) :
    mfderiv (IP n) (IC n) particleCotPack z = ContinuousLinearMap.id ℝ (Phase n) := by
  have h := mfderivWithin_range_extChartAt_symm (I := IC n) (x := particleCotPack z)
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ,
    particleNativeCotExtChart_inverse,particleNativeCotExtChart] at h
  exact h

private def particleProjection {n : ℕ} (q : ParticleCotangent n) : Configuration n := q.proj

private theorem particleProjection_mfderiv {n : ℕ} (q : ParticleCotangent n) :
    mfderiv (IC n) (IB n) particleProjection q =
      ContinuousLinearMap.fst ℝ (Configuration n) (ConfigDual n) := by
  let F := ContinuousLinearMap.fst ℝ (Configuration n) (ConfigDual n)
  have h : particleProjection = F ∘ particleCotCoords := rfl
  have hc := (particleCotCoords_smooth n q).mdifferentiableAt (by simp)
  rw [h,mfderiv_comp q F.mdifferentiableAt hc,F.mfderiv_eq,particleNativeCotCoords_mfderiv]
  exact ContinuousLinearMap.comp_id F

def actualParticleTautological {n : ℕ} (q : ParticleCotangent n) :
    TangentSpace (IC n) q →L[ℝ] ℝ :=
  q.snd.comp (mfderiv (IC n) (IB n) particleProjection q)

private def actualParticleTautologicalInChart {n : ℕ} (q : ParticleCotangent n) (z : Phase n) :
    PhaseOne n :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((actualParticleTautological ((extChartAt (IC n) q).symm z)).comp
      (mfderiv (IP n) (IC n) (extChartAt (IC n) q).symm z))

private def particleTautologicalChartLinear (n : ℕ) : Phase n →L[ℝ] PhaseOne n :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ (Phase n) (Configuration n) ℝ).flip
      (ContinuousLinearMap.fst ℝ (Configuration n) (ConfigDual n))).comp
        (ContinuousLinearMap.snd ℝ (Configuration n) (ConfigDual n)))

private theorem particleTautologicalInChart_eq {n : ℕ} (q : ParticleCotangent n) :
    actualParticleTautologicalInChart q = particleTautologicalChartLinear n := by
  funext z
  rw [actualParticleTautologicalInChart,particleNativeCotExtChart_inverse,
    particleNativeCotPack_mfderiv,actualParticleTautological,particleProjection_mfderiv,
    ContinuousLinearMap.comp_id]
  rfl

def actualParticleCanonicalTwo {n : ℕ} (q : ParticleCotangent n) : PhaseTwo n :=
  -ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (actualParticleTautologicalInChart q) (particleCotCoords q))

theorem actualParticleCanonicalTwo_eval {n : ℕ} (q : ParticleCotangent n) (u v : Phase n) :
    actualParticleCanonicalTwo q ![u,v] = v.2 u.1 - u.2 v.1 := by
  have hD := ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := Phase n) (F := PhaseOne n)
    (x := particleCotCoords q) (particleTautologicalChartLinear n)
  rw [actualParticleCanonicalTwo,particleTautologicalInChart_eq,hD]
  have h (w : Fin 2 → Phase n) :
      ContinuousAlternatingMap.alternatizeUncurryFin (particleTautologicalChartLinear n) w =
        (w 0).2 (w 1).1 - (w 1).2 (w 0).1 := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
    change (-1 : ℤ) ^ (0 : Fin 2).val • (w 0).2 (((0 : Fin 2).removeNth w) 0).1 +
      (-1 : ℤ) ^ (1 : Fin 2).val • (w 1).2 (((1 : Fin 2).removeNth w) 0).1 = _
    simp [Fin.removeNth_apply,sub_eq_add_neg]
  change -(ContinuousAlternatingMap.alternatizeUncurryFin (particleTautologicalChartLinear n)
    ![u,v]) = _
  rw [h]
  change -(u.2 v.1 - v.2 u.1) = _
  ring

/-- The original dual kinetic energy on the actual fixed cotangent fiber. -/
def actualParticleDualKinetic {n : ℕ} (m : Fin n → ℝ) (ξ : ConfigDual n) : ℝ :=
  (1/2 : ℝ) * ξ (actualParticleMassDualInverse m ξ)

def actualParticleHamiltonian {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (q : ParticleCotangent n) : ℝ :=
  actualParticleDualKinetic m q.snd + V q.proj

private theorem massDual_diag {n : ℕ} (m : Fin n → ℝ) (u : Configuration n) :
    actualParticleMassDual m u u = 2 * actualParticleKinetic m u := by
  rw [actualParticleMassDual_eval,actualParticleKinetic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_self_eq_norm_sq]
  ring

theorem actualParticleHamiltonian_literal_dual_value {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleCotangent n) :
    let u : Configuration n := (actualParticleLegendreInverse m q).snd
    actualParticleHamiltonian m V q = q.snd u - actualParticleLagrangian m V q.proj u := by
  let ξ : ConfigDual n := q.snd
  let u := actualParticleMassDualInverse m ξ
  have h := actualMassDual_right_inv m hm ξ
  have hu : ξ u = 2 * actualParticleKinetic m u :=
    (DFunLike.congr_fun h u).symm.trans (massDual_diag m u)
  change (1/2 : ℝ) * ξ u + V q.proj = ξ u - (actualParticleKinetic m u - V q.proj)
  rw [hu]
  ring

private theorem massInverse_pair_symm {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (p r : ConfigDual n) :
    p (actualParticleMassDualInverse m r) = r (actualParticleMassDualInverse m p) := by
  let u := actualParticleMassDualInverse m p
  let v := actualParticleMassDualInverse m r
  calc
    p v = actualParticleMassDual m u v :=
      (DFunLike.congr_fun (actualMassDual_right_inv m hm p) v).symm
    _ = actualParticleMassDual m v u := by
      rw [actualParticleMassDual_eval,actualParticleMassDual_eval]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm]
    _ = r u := DFunLike.congr_fun (actualMassDual_right_inv m hm r) u

theorem actualParticleDualKinetic_hasFDerivAt {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (ξ : ConfigDual n) :
    HasFDerivAt (actualParticleDualKinetic m)
      (ContinuousLinearMap.apply ℝ ℝ (actualParticleMassDualInverse m ξ)) ξ := by
  let L := actualParticleMassDualInverse m
  let I := ContinuousLinearMap.id ℝ (ConfigDual n)
  have hh := (I.hasFDerivAt.clm_apply (x := ξ) L.hasFDerivAt).const_mul (1/2 : ℝ)
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  change (1/2 : ℝ) * (ξ (L p) + p (L ξ)) = p (L ξ)
  rw [massInverse_pair_symm m hm ξ p]
  ring

private def particleChartHamiltonian {n : ℕ} (m : Fin n → ℝ) (V : Configuration n → ℝ)
    (z : Phase n) : ℝ := actualParticleDualKinetic m z.2 + V z.1

theorem actualParticleHamiltonian_smooth {n : ℕ} (m : Fin n → ℝ)
    (V : Configuration n → ℝ) (hV : ContDiff ℝ ∞ V) :
    ContMDiff (IC n) IR ∞ (actualParticleHamiltonian m V) := by
  have hQ : ContDiff ℝ ∞ (actualParticleDualKinetic m) :=
    contDiff_const.mul
      (contDiff_id.clm_apply (actualParticleMassDualInverse m).contDiff)
  have hH : ContDiff ℝ ∞ (particleChartHamiltonian m V) :=
    (hQ.comp contDiff_snd).add (hV.comp contDiff_fst)
  exact hH.contMDiff.comp (particleCotCoords_smooth n)

theorem actualParticleHamiltonian_mfderiv {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleCotangent n)
    (hV : DifferentiableAt ℝ V q.proj) (u : Phase n) :
    (mfderiv (IC n) IR (actualParticleHamiltonian m V) q u : ℝ) =
      u.2 (actualParticleMassDualInverse m q.snd) + fderiv ℝ V q.proj u.1 := by
  let z := particleCotCoords q
  let S := ContinuousLinearMap.snd ℝ (Configuration n) (ConfigDual n)
  let F := ContinuousLinearMap.fst ℝ (Configuration n) (ConfigDual n)
  have hH : HasFDerivAt (particleChartHamiltonian m V)
      ((ContinuousLinearMap.apply ℝ ℝ (actualParticleMassDualInverse m z.2)).comp S +
        (fderiv ℝ V z.1).comp F) z :=
    ((actualParticleDualKinetic_hasFDerivAt m hm z.2).comp z S.hasFDerivAt).add
      (hV.hasFDerivAt.comp z F.hasFDerivAt)
  have hC := (particleCotCoords_smooth n q).mdifferentiableAt (by simp)
  have he : actualParticleHamiltonian m V = particleChartHamiltonian m V ∘ particleCotCoords := rfl
  rw [he,mfderiv_comp q hH.differentiableAt.mdifferentiableAt hC,
    particleNativeCotCoords_mfderiv,mfderiv_eq_fderiv,hH.fderiv]
  rfl

/-- The signed Hamiltonian vector on the actual native cotangent tangent. -/
def actualParticleHamiltonField {n : ℕ} (m : Fin n → ℝ) (V : Configuration n → ℝ)
    (q : ParticleCotangent n) : Phase n :=
  (actualParticleMassDualInverse m q.snd,-fderiv ℝ V q.proj)

theorem actualParticleHamiltonField_contract {n : ℕ} (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (V : Configuration n → ℝ) (q : ParticleCotangent n)
    (hV : DifferentiableAt ℝ V q.proj) (u : Phase n) :
    actualParticleCanonicalTwo q ![actualParticleHamiltonField m V q,u] =
      mfderiv (IC n) IR (actualParticleHamiltonian m V) q u := by
  rw [actualParticleCanonicalTwo_eval,actualParticleHamiltonian_mfderiv m hm V q hV]
  change u.2 (actualParticleMassDualInverse m q.snd) - (-fderiv ℝ V q.proj) u.1 = _
  rw [_root_.neg_apply,sub_neg_eq_add]

#print axioms actualParticleCanonicalTwo_eval
#print axioms actualParticleHamiltonian_literal_dual_value
#print axioms actualParticleDualKinetic_hasFDerivAt
#print axioms actualParticleHamiltonian_smooth
#print axioms actualParticleHamiltonian_mfderiv
#print axioms actualParticleHamiltonField_contract
end CannasHarness.Chapter19ActualParticleHamiltonian
