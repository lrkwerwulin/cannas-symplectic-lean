import CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
import CannasHarness.Chapter29ActualFacetFullAffineHamiltonian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetAuthorFullAffineHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
open CannasHarness.Chapter29ActualFacetFullAffineHamiltonian
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "Vg" => (↥A.indices → ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "Eg" => CircleProductModel ↥A.indices
local notation "Ga" => standardCircleProductChartedSpace ↥A.indices
local notation "Ia" => 𝓘(ℝ,EA)
local notation "Ig" => 𝓘(ℝ,Eg)
local notation "Ivg" => 𝓘(ℝ,Vg)
local notation "eg" => (actualStockPeriodExp (K := ↥A.indices))
local notation "Jg" => facetStockPeriodLieEquiv ↥A.indices
local notation "D" => facetAuthorDilation A
local notation "ωw" => facetAuthorAmbientNativeForm A
local notation "Vel" => facetActualStockPeriodAmbientVelocity A

/-- The literal author-coordinate ambient orbit, for the unchanged
full coordinate torus in the actual period-one parameters. -/
def facetAuthorAmbientPeriodOrbit (w : EA) (u : Vg) : EA :=
  facetRotation A (eg u) w

/-- The positive 2πi velocity is the derivative of the real ambient
rotation in w-coordinates, at every point and in all phase directions. -/
theorem facetAuthorAmbientPeriodOrbit_mfderiv (w : EA) (a : Vg) :
    (mfderiv Ivg Ia (facetAuthorAmbientPeriodOrbit A w) 0 : Vg →L[ℝ] EA) a = Vel w a := by
  letI := Ga
  let jG : G → EA := fun g i ↦ (g i : ℂ)
  let L : Eg →L[ℝ] EA := mfderiv Ig Ia jG 1
  let E : Vg →L[ℝ] Eg := (Jg).toContinuousLinearMap
  let M : EA →L[ℝ] EA := ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.mul ℂ ℂ (w i)).restrictScalars ℝ).comp (ContinuousLinearMap.proj i)
  have hExp : HasMFDerivAt Ivg Ig eg 0 E :=
    ((actualStockPeriodExp_native_smooth (K := ↥A.indices) 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have hCo : HasMFDerivAt Ig Ia jG (eg 0) L := by
    rw [actualStockPeriodExp_zero]
    exact (((standardCircleProduct_complex_coe_contMDiff ↥A.indices) 1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hM : HasMFDerivAt Ia Ia M ((jG ∘ eg) 0) M := M.hasFDerivAt.hasMFDerivAt
  have hR : HasMFDerivAt Ivg Ia (M ∘ (jG ∘ eg)) 0 (M.comp (L.comp E)) :=
    hM.comp (0 : Vg) (hCo.comp (0 : Vg) hExp)
  have he : facetAuthorAmbientPeriodOrbit A w = M ∘ (jG ∘ eg) := by
    funext u i
    change (eg u i : ℂ) * w i = w i * (eg u i : ℂ)
    exact mul_comm _ _
  rw [he]
  have hr := DFunLike.congr_fun hR.mfderiv a
  change (mfderiv Ivg Ia (M ∘ (jG ∘ eg)) 0) a = M (L (Jg a)) at hr
  have hc := facetStockPeriodLieEquiv_complex ↥A.indices a
  change L (Jg a) = fun i ↦ ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I at hc
  rw [hc] at hr
  refine hr.trans ?_
  funext i
  change w i * ((((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I)) = _
  exact mul_comm _ _

/-- The derivative of the full affine w pairing, not just the
coefficient restricted to the normal kernel. -/
def facetAuthorFullAffineValueJet (w : EA) (a : Vg) : EA →L[ℝ] ℝ :=
  (facetFullAffineValueJet A (D w) a).comp (D).toContinuousLinearMap

local notation "JW" => facetAuthorFullAffineValueJet A

theorem facetAuthorFullAffineValue_hasFDerivAt (w : EA) (a : Vg) :
    HasFDerivAt (fun x : EA ↦ facetAuthorAffineValue A x a) (JW w a) w := by
  have he : (fun x : EA ↦ facetAuthorAffineValue A x a) =
      (fun z : EA ↦ facetAffineValue A z a) ∘ D :=
    funext (fun x ↦ facetAuthorAffineValue_eq_normalized A x a)
  rw [he]
  exact (facetFullAffineValue_hasFDerivAt A (D w) a).comp w (facetAuthorDilation_hasFDerivAt A w)

theorem facetAuthorFullAffineValueJet_eval (w v : EA) (a : Vg) :
    JW w a v = -((2 * Real.pi) * ∑ i, a i * ((w i).re * (v i).re + (w i).im * (v i).im)) := by
  rw [facetAuthorFullAffineValueJet,ContinuousLinearMap.comp_apply,facetFullAffineValueJet_eval]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a i * ((D w i).re * (D v i).re + (D w i).im * (D v i).im) = _
  simp only [facetAuthorDilation_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  calc
    _ = facetAuthorDilationScale ^ 2 *
        (a i * ((w i).re * (v i).re + (w i).im * (v i).im)) := by ring
    _ = _ := by rw [facetAuthorDilationScale_sq]

/-- In literal book coordinates the form has coefficient one and the
affine moment has the derivative of the negative π-square, not the
negative half-square. The period-one generator supplies the factor 2π. -/
theorem facetAuthorFullAmbientHamiltonian (w v : EA) (a : Vg) :
    Form.eval₂ ωw w ((mfderiv Ivg Ia (facetAuthorAmbientPeriodOrbit A w) 0 : Vg →L[ℝ] EA) a) v =
      JW w a v := by
  rw [facetAuthorAmbientPeriodOrbit_mfderiv,facetAuthorAmbientNativeForm_eval,
    facetAuthorFullAffineValueJet_eval,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [facetActualStockPeriodAmbientVelocity,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
    sub_zero,zero_add,add_zero,zero_sub]
  ring

#print axioms facetAuthorAmbientPeriodOrbit_mfderiv
#print axioms facetAuthorFullAffineValue_hasFDerivAt
#print axioms facetAuthorFullAffineValueJet_eval
#print axioms facetAuthorFullAmbientHamiltonian
end CannasHarness.Chapter29ActualFacetAuthorFullAffineHamiltonian
