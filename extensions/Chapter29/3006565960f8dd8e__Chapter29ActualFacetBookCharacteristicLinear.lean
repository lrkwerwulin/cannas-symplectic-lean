import CannasHarness.Chapter29ActualFacetNativeZeroJet
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "N" => facetNormalKernel A
local notation "Kstar" => facetRestrictedMomentTarget A
local notation "Jet" => facetRestrictedMomentJet A

local instance facetCharTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance facetCharTargetReal (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance

/-- The literal normalized book ambient tensor, now bundled as a real
continuous bilinear map; the order is dx∧dy and the coefficient 1/(2π). -/
def facetBookAmbientTensorCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • ∑ i : ↥A.indices,
    ((facetReProjection A i).smulRight (facetImProjection A i) -
      (facetImProjection A i).smulRight (facetReProjection A i))

theorem facetBookAmbientTensorCLM_eval (u w : E) :
    facetBookAmbientTensorCLM A u w = (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u w := by
  simp only [facetBookAmbientTensorCLM,facetAmbientStandardTensor,smul_apply,
    sum_apply,sub_apply,ContinuousLinearMap.smulRight_apply,
    facetReProjection,facetImProjection,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]

theorem facetBookAmbientTensorCLM_self (u : E) :
    facetBookAmbientTensorCLM A u u = 0 := by
  rw [facetBookAmbientTensorCLM_eval,facetAmbientStandardTensor]
  simp [mul_comm]

theorem facetBookAmbientTensorCLM_nondegenerate (u : E)
    (hu : ∀ w, facetBookAmbientTensorCLM A u w = 0) : u = 0 := by
  let w : E := fun i ↦ Complex.I * u i
  have hw : facetAmbientStandardTensor A u w = ∑ i, Complex.normSq (u i) := by
    unfold facetAmbientStandardTensor
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      zero_sub,Complex.normSq_apply]
    ring
  have h := hu w
  rw [facetBookAmbientTensorCLM_eval,hw] at h
  have hs : ∑ i, Complex.normSq (u i) = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by positivity))
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (u j))).mp hs i
    (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp hi

/-- The actual ambient candidate velocity of (exp(2πit aᵢ)zᵢ) at t=0. -/
def facetPeriodFundamentalLinear (z : E) : N →L[ℝ] E :=
  ContinuousLinearMap.pi fun i ↦
    ((2 * Real.pi) • ((ContinuousLinearMap.proj i).comp (facetNormalKernel A).subtypeL)).smulRight (Complex.I * z i)

theorem facetPeriodFundamentalLinear_eval (z : E) (a : N) (i : ↥A.indices) :
    facetPeriodFundamentalLinear A z a i = ((2 * Real.pi * a.val i : ℝ) : ℂ) * Complex.I * z i := by
  change ((2 * Real.pi) * a.val i) • (Complex.I * z i) = _
  rw [Complex.real_smul]
  exact (mul_assoc _ _ _).symm

/-- The sign and normalizing coefficient are tested on all ambient tangent
vectors: Ω((2πi a)z,w)=dν(z)w(a), with ν_i=b_i−|z_i|²/2. -/
theorem facetBookFundamental_contraction (z w : E) (a : N) :
    facetBookAmbientTensorCLM A (facetPeriodFundamentalLinear A z a) w =
      Jet z w a := by
  rw [facetBookAmbientTensorCLM_eval,facetRestrictedMomentJet_value,facetAmbientStandardTensor]
  have hsum : (∑ i, ((facetPeriodFundamentalLinear A z a i).re * (w i).im -
      (facetPeriodFundamentalLinear A z a i).im * (w i).re)) =
        ∑ i, (2 * Real.pi) * (-(a.val i * ((z i).re * (w i).re + (z i).im * (w i).im))) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [facetPeriodFundamentalLinear_eval,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      sub_zero,zero_add,add_zero,zero_sub]
    ring
  rw [hsum,← Finset.mul_sum,inv_mul_cancel_left₀ (by positivity),Finset.sum_neg_distrib]

/-- These explicit velocities are tangent to the true real zero-fibre jet
because each individual radius has zero first derivative. -/
theorem facetPeriodFundamental_mem_levelTangent (z : E) (a : N) :
    facetPeriodFundamentalLinear A z a ∈ facetLevelTangentKernel A z := by
  change Jet z (facetPeriodFundamentalLinear A z a) = 0
  apply ContinuousLinearMap.ext
  intro b
  simp only [facetRestrictedMomentJet_value,zero_apply]
  have hv (i : ↥A.indices) :
      (z i).re * (facetPeriodFundamentalLinear A z a i).re +
        (z i).im * (facetPeriodFundamentalLinear A z a i).im = 0 := by
    simp only [facetPeriodFundamentalLinear_eval,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      sub_zero,zero_add,add_zero,zero_sub]
    ring
  simp [hv]

theorem facetPeriodFundamental_injective_of_onto (z : E) (hJ : Surjective (Jet z)) :
    Injective (facetPeriodFundamentalLinear A z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply (Module.evalEquiv ℝ N).injective
  apply LinearMap.ext
  intro f
  change f a = f 0
  obtain ⟨w,hw⟩ := hJ f.toContinuousLinearMap
  rw [map_zero]
  have h := facetBookFundamental_contraction A z w a
  rwa [ha,map_zero,zero_apply,hw,eq_comm] at h

/-- Actual symplectic annihilator of ker dν, not just the inclusion of
the fundamental vectors. Factoring a functional by the true surjective dν
and finite-dimensional evaluation constructs the normal-kernel vector. -/
theorem facetBookAmbient_annihilates_level_iff (z u : E) (hJ : Surjective (Jet z)) :
    (∀ w : facetLevelTangentKernel A z, facetBookAmbientTensorCLM A u w.val = 0) ↔
      ∃ a : N, facetPeriodFundamentalLinear A z a = u := by
  constructor
  · intro h
    let J : E →ₗ[ℝ] Kstar := (Jet z).toLinearMap
    let f : E →ₗ[ℝ] ℝ := (facetBookAmbientTensorCLM A u).toLinearMap
    have hz : J.ker ≤ f.ker := fun w hw ↦ h ⟨w,hw⟩
    let e := J.quotKerEquivOfSurjective hJ
    let d : Kstar →ₗ[ℝ] ℝ := (J.ker.liftQ f hz).comp e.symm.toLinearMap
    have hd (w : E) : d (Jet z w) = facetBookAmbientTensorCLM A u w := by
      change (J.ker.liftQ f hz) (e.symm (J w)) = _
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
      rfl
    let D : Module.Dual ℝ (Module.Dual ℝ N) := d.comp LinearMap.toContinuousLinearMap.toLinearMap
    let a : N := (Module.evalEquiv ℝ N).symm D
    have ha (w : E) : Jet z w a = d (Jet z w) := by
      have hh := Module.apply_evalEquiv_symm_apply ℝ N (Jet z w).toLinearMap D
      change (Jet z w) a = d (LinearMap.toContinuousLinearMap (Jet z w).toLinearMap) at hh
      exact hh
    refine ⟨a,sub_eq_zero.mp (facetBookAmbientTensorCLM_nondegenerate A _ fun w ↦ ?_)⟩
    rw [map_sub,sub_apply,facetBookFundamental_contraction,ha,hd,sub_self]
  · rintro ⟨a,rfl⟩ w
    rw [facetBookFundamental_contraction]
    exact DFunLike.congr_fun (show Jet z w.val = 0 from w.property) a

#print axioms facetBookAmbientTensorCLM_eval
#print axioms facetBookAmbientTensorCLM_self
#print axioms facetBookAmbientTensorCLM_nondegenerate
#print axioms facetPeriodFundamentalLinear_eval
#print axioms facetBookFundamental_contraction
#print axioms facetPeriodFundamental_mem_levelTangent
#print axioms facetPeriodFundamental_injective_of_onto
#print axioms facetBookAmbient_annihilates_level_iff
end CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
