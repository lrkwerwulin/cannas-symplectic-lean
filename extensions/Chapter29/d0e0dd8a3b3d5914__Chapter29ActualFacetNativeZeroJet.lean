import CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

local instance facetJetTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetJetTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

def facetAffineJet (z : ↥A.indices → ℂ) :
    (↥A.indices → ℂ) →L[ℝ] (↥A.indices → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    -((facetReProjection A i z) • facetReProjection A i + (facetImProjection A i z) • facetImProjection A i)

theorem facetAffineJet_value (z u : ↥A.indices → ℂ) (i : ↥A.indices) :
    facetAffineJet A z u i = -((z i).re * (u i).re + (z i).im * (u i).im) := rfl

theorem facetAffineComponents_hasFDerivAt (z : ↥A.indices → ℂ) :
    HasFDerivAt (facetAffineComponents A) (facetAffineJet A z) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  let R := facetReProjection A i
  let Q := facetImProjection A i
  have hR := R.hasFDerivAt (x:=z)
  have hQ := Q.hasFDerivAt (x:=z)
  have h := (hasFDerivAt_const (A.bounds i.val) z).sub
    (((hR.mul hR).add (hQ.mul hQ)).const_smul (1/2 : ℝ))
  convert h using 1
  · funext u
    change A.bounds i.val - (R u * R u + Q u * Q u) / 2 = _
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
    ring
  · ext u
    simp only [sub_apply,zero_apply,
      neg_apply,add_apply,
      smul_apply,smul_eq_mul]
    ring

/-- The signed Fréchet derivative of the actual affine kernel moment. -/
def facetRestrictedMomentJet (z : ↥A.indices → ℂ) :
    (↥A.indices → ℂ) →L[ℝ] facetRestrictedMomentTarget A :=
  (facetDualPairing A).comp (facetAffineJet A z)

theorem facetRestrictedMoment_hasFDerivAt (z : ↥A.indices → ℂ) :
    HasFDerivAt (facetRestrictedMoment A) (facetRestrictedMomentJet A z) z :=
  (facetDualPairing A).hasFDerivAt.comp z (facetAffineComponents_hasFDerivAt A z)

theorem facetRestrictedMoment_fderiv (z : ↥A.indices → ℂ) :
    fderiv ℝ (facetRestrictedMoment A) z = facetRestrictedMomentJet A z :=
  (facetRestrictedMoment_hasFDerivAt A z).fderiv

theorem facetRestrictedMomentJet_value (z u : ↥A.indices → ℂ) (a : facetNormalKernel A) :
    facetRestrictedMomentJet A z u a =
      -(∑ i, a.val i * ((z i).re * (u i).re + (z i).im * (u i).im)) := by
  rw [facetRestrictedMomentJet,ContinuousLinearMap.comp_apply,facetDualPairing_eval,← Finset.sum_neg_distrib]
  simp only [facetAffineJet_value,mul_neg]

abbrev facetLevelTangentKernel (z : ↥A.indices → ℂ) := (facetRestrictedMomentJet A z).ker

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

include he in
theorem facetRestrictedMomentJet_relabel (z : ↥A.indices → ℂ) :
    (facetRestrictedMomentJet B (facetAmbientRelabel A B e z)).comp (facetReindexComplex A B e) =
      (facetRestrictedMomentTargetRelabel A B e he).toContinuousLinearMap.comp
        (facetRestrictedMomentJet A z) := by
  have hf : facetRestrictedMoment B ∘ facetAmbientRelabel A B e =
      (facetRestrictedMomentTargetRelabel A B e he).toContinuousLinearMap ∘ facetRestrictedMoment A :=
    funext (facetRestrictedMoment_relabel A B e he)
  have h₁ := (facetRestrictedMoment_hasFDerivAt B (facetAmbientRelabel A B e z)).comp z
    (facetReindexComplex_hasFDerivAt A B e z)
  have h₂ := (facetRestrictedMomentTargetRelabel A B e he).toContinuousLinearMap.hasFDerivAt.comp z
    (facetRestrictedMoment_hasFDerivAt A z)
  rw [hf] at h₁
  exact h₁.unique h₂

include he in
theorem facetLevelTangentKernel_relabel_iff (z u : ↥A.indices → ℂ) :
    u ∈ facetLevelTangentKernel A z ↔
      facetAmbientRelabel A B e u ∈ facetLevelTangentKernel B (facetAmbientRelabel A B e z) := by
  change facetRestrictedMomentJet A z u = 0 ↔
    facetRestrictedMomentJet B (facetAmbientRelabel A B e z) (facetAmbientRelabel A B e u) = 0
  have h := DFunLike.congr_fun (facetRestrictedMomentJet_relabel A B e he z) u
  change facetRestrictedMomentJet B (facetAmbientRelabel A B e z) (facetAmbientRelabel A B e u) =
    (facetRestrictedMomentTargetRelabel A B e he) (facetRestrictedMomentJet A z u) at h
  rw [h, (facetRestrictedMomentTargetRelabel A B e he).map_eq_zero_iff]

include he in
theorem facetRestrictedMoment_onto_relabel_iff (z : ↥A.indices → ℂ) :
    Surjective (fderiv ℝ (facetRestrictedMoment A) z) ↔
    Surjective (fderiv ℝ (facetRestrictedMoment B) (facetAmbientRelabel A B e z)) := by
  simp only [facetRestrictedMoment_fderiv]
  let C := facetRestrictedMomentTargetRelabel A B e he
  let L := facetAmbientRelabel A B e
  have h (u : ↥A.indices → ℂ) :
      facetRestrictedMomentJet B (L z) (L u) = C (facetRestrictedMomentJet A z u) :=
    DFunLike.congr_fun (facetRestrictedMomentJet_relabel A B e he z) u
  constructor
  · intro hA y
    obtain ⟨u,hu⟩ := hA (C.symm y)
    exact ⟨L u,(h u).trans (by rw [hu,C.apply_symm_apply])⟩
  · intro hB x
    obtain ⟨v,hv⟩ := hB (C x)
    refine ⟨L.symm v,C.injective ?_⟩
    rw [← h (L.symm v),L.apply_symm_apply,hv]

def facetLevelTangentRelabel (z : ↥A.indices → ℂ) :
    facetLevelTangentKernel A z ≃L[ℝ]
      facetLevelTangentKernel B (facetAmbientRelabel A B e z) :=
  let L := facetAmbientRelabel A B e
  let h := facetLevelTangentKernel_relabel_iff A B e he z
  { toFun := fun u ↦ ⟨L u.val,(h u.val).mp u.property⟩
    invFun := fun u ↦ ⟨L.symm u.val,(h _).mpr (by rw [L.apply_symm_apply]; exact u.property)⟩
    left_inv := fun u ↦ Subtype.ext (L.symm_apply_apply u.val)
    right_inv := fun u ↦ Subtype.ext (L.apply_symm_apply u.val)
    map_add' := fun _ _ ↦ Subtype.ext (L.map_add _ _)
    map_smul' := fun r u ↦ Subtype.ext (L.map_smul r u.val)
    continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

@[simp]
theorem facetLevelTangentRelabel_value (z : ↥A.indices → ℂ) (u : facetLevelTangentKernel A z) :
    (facetLevelTangentRelabel A B e he z u).val = facetAmbientRelabel A B e u.val := rfl

#print axioms facetRestrictedMomentJet_value
#print axioms facetRestrictedMoment_fderiv
#print axioms facetRestrictedMomentJet_relabel
#print axioms facetRestrictedMoment_onto_relabel_iff
#print axioms facetLevelTangentRelabel_value
end CannasHarness.Chapter29ActualFacetNativeZeroJet
