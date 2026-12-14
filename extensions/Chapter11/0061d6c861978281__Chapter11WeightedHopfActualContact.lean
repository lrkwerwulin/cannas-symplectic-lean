import CannasHarness.Chapter11OriginalHopfS3ContactPositive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! A concrete positive perturbation of the original Cannas Hopf model,
not a literally printed example. On the same real unit sphere the form
is the original covector divided by the positive weighted radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section

namespace CannasHarness.Smooth.Ch11WeightedHopf
open Ch11OriginalHopfPositive
open scoped ContDiff InnerProductSpace

abbrev AmbientCov := Ambient →L[ℝ] ℝ

def weightedCoord (i : Fin 4) : AmbientCov := EuclideanSpace.proj i

def weightedBilinear : Ambient →L[ℝ] AmbientCov :=
  let L := ContinuousLinearMap.smulRightL ℝ Ambient AmbientCov
  L (weightedCoord 0) (weightedCoord 1) - L (weightedCoord 1) (weightedCoord 0) +
    (L (weightedCoord 2) (weightedCoord 3) - L (weightedCoord 3) (weightedCoord 2))

theorem weighted_bilinear_value (u v : Ambient) :
    weightedBilinear u v = u 0 * v 1 - u 1 * v 0 + (u 2 * v 3 - u 3 * v 2) := by
  rfl

def weightedOriginalAmbientCov : Ambient →L[ℝ] AmbientCov :=
  (1/2 : ℝ) • weightedBilinear

theorem weighted_original_ambient_cov_value (u v : Ambient) :
    weightedOriginalAmbientCov u v = weightedBilinear u v / 2 := by
  change (1/2 : ℝ) * weightedBilinear u v = _
  ring

theorem weighted_original_ambient_cov_restricts (p : ActualUnitSphere) (v : Ambient) :
    weightedOriginalAmbientCov p.1 v = originalContactValue p v := by
  rw [weighted_original_ambient_cov_value, weighted_bilinear_value, originalContactValue]

def weightedRadius (a b : ℝ) (p : Ambient) : ℝ :=
  a * ((p 0)^2 + (p 1)^2) + b * ((p 2)^2 + (p 3)^2)

def weightedRadiusDerivative (a b : ℝ) (p : Ambient) : AmbientCov :=
  (2*a*p 0) • weightedCoord 0 + (2*a*p 1) • weightedCoord 1 +
    ((2*b*p 2) • weightedCoord 2 + (2*b*p 3) • weightedCoord 3)

theorem weighted_radius_derivative_value (a b : ℝ) (p v : Ambient) :
    weightedRadiusDerivative a b p v =
      2*a*(p 0*v 0+p 1*v 1) + 2*b*(p 2*v 2+p 3*v 3) := by
  change (2*a*p 0)*v 0+(2*a*p 1)*v 1+((2*b*p 2)*v 2+(2*b*p 3)*v 3) = _
  ring

theorem weighted_radius_hasFDerivAt (a b : ℝ) (p : Ambient) :
    HasFDerivAt (weightedRadius a b) (weightedRadiusDerivative a b p) p := by
  have hf (i : Fin 4) : HasFDerivAt (fun z : Ambient => (z i)^2)
      ((2*p i) • weightedCoord i) p := by
    have h := (weightedCoord i).hasFDerivAt (x := p)
    change HasFDerivAt (fun z : Ambient => z i) (weightedCoord i) p at h
    simpa only [Nat.reduceSub,pow_one,two_nsmul,two_mul] using h.pow 2
  have h := (((hf 0).add (hf 1)).const_mul a).add (((hf 2).add (hf 3)).const_mul b)
  refine h.congr_fderiv ?_
  ext v
  rw [weighted_radius_derivative_value]
  change a * ((2*p 0)*v 0 + (2*p 1)*v 1) + b * ((2*p 2)*v 2 + (2*p 3)*v 3) = _
  ring

theorem weighted_sphere_sum_squares (p : ActualUnitSphere) :
    (p.1 0)^2 + (p.1 1)^2 + ((p.1 2)^2 + (p.1 3)^2) = 1 := by
  have h := actual_radius_squared_is_real_euclidean p.1
  rw [actual_unit_sphere_norm,one_pow,actualSquaredRadius,Fin.sum_univ_four] at h
  linarith only [h]

theorem weighted_sphere_radius_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : ActualUnitSphere) :
    0 < weightedRadius a b p.1 := by
  have h₁ : 0 ≤ (p.1 0)^2+(p.1 1)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ : 0 ≤ (p.1 2)^2+(p.1 3)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := weighted_sphere_sum_squares p
  unfold weightedRadius
  rcases h₁.eq_or_lt with he | he
  · rw [← he,mul_zero,zero_add]
    have h3 : 0 < (p.1 2)^2+(p.1 3)^2 := by linarith only [h,he]
    exact mul_pos hb h3
  · exact add_pos_of_pos_of_nonneg (mul_pos ha he) (mul_nonneg hb.le h₂)

theorem weighted_radius_smooth (a b : ℝ) : ContDiff ℝ ∞ (weightedRadius a b) :=
  let h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Ambient => (z i)^2) :=
    (weightedCoord i).contDiff.pow 2
  (contDiff_const.mul ((h 0).add (h 1))).add (contDiff_const.mul ((h 2).add (h 3)))

def weightedAmbientCov (a b : ℝ) (p : Ambient) : AmbientCov :=
  (weightedRadius a b p)⁻¹ • weightedOriginalAmbientCov p

def weightedContactValue (a b : ℝ) (p : ActualUnitSphere) (v : Ambient) : ℝ :=
  weightedAmbientCov a b p.1 v

theorem weighted_contact_value_exact (a b : ℝ) (p : ActualUnitSphere) (v : Ambient) :
    weightedContactValue a b p v = originalContactValue p v / weightedRadius a b p.1 := by
  change (weightedRadius a b p.1)⁻¹ * weightedOriginalAmbientCov p.1 v = _
  rw [weighted_original_ambient_cov_restricts, div_eq_mul_inv, mul_comm]

theorem weighted_contact_same_kernel {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p : ActualUnitSphere) (v : Ambient) :
    weightedContactValue a b p v = 0 ↔ originalContactValue p v = 0 := by
  rw [weighted_contact_value_exact,div_eq_zero_iff,
    or_iff_left (weighted_sphere_radius_pos ha hb p).ne']

theorem weighted_ambient_cov_smooth_at (a b : ℝ) (p : Ambient)
    (hp : weightedRadius a b p ≠ 0) : ContDiffAt ℝ ∞ (weightedAmbientCov a b) p :=
  ((weighted_radius_smooth a b).contDiffAt.inv hp).smul weightedOriginalAmbientCov.contDiff.contDiffAt

def weightedAmbientExterior (a b : ℝ) (p u v : Ambient) : ℝ :=
  fderiv ℝ (weightedAmbientCov a b) p u v - fderiv ℝ (weightedAmbientCov a b) p v u

theorem weighted_ambient_exterior_exact (a b : ℝ) (p u v : Ambient)
    (hp : weightedRadius a b p ≠ 0) :
    weightedAmbientExterior a b p u v =
      (weightedRadius a b p)⁻¹ * weightedBilinear u v -
      (weightedRadius a b p)⁻¹ ^ 2 *
        (weightedRadiusDerivative a b p u * weightedOriginalAmbientCov p v -
          weightedRadiusDerivative a b p v * weightedOriginalAmbientCov p u) := by
  have d := weighted_radius_hasFDerivAt a b p
  have hi := (hasDerivAt_inv hp).hasFDerivAt.comp p d
  have h := (hi.smul (weightedOriginalAmbientCov.hasFDerivAt (x := p))).fderiv
  unfold weightedAmbientExterior weightedAmbientCov
  rw [show (fun x : Ambient => (weightedRadius a b x)⁻¹ • weightedOriginalAmbientCov x) =
      ((fun y : ℝ => y⁻¹) ∘ weightedRadius a b) • (weightedOriginalAmbientCov : Ambient → AmbientCov) from rfl, h]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Function.comp_apply]
  have hs : weightedOriginalAmbientCov u v - weightedOriginalAmbientCov v u =
      weightedBilinear u v := by
    rw [weighted_original_ambient_cov_value, weighted_original_ambient_cov_value,
      weighted_bilinear_value u v, weighted_bilinear_value v u]
    ring
  rw [← hs, inv_pow]
  ring

def weightedReebAmbient (a b : ℝ) (p : Ambient) : Ambient :=
  !₂[-2*a*p 1, 2*a*p 0, -2*b*p 3, 2*b*p 2]

def weightedReebField (a b : ℝ) (p : ActualUnitSphere) : Ambient := weightedReebAmbient a b p.1

theorem weighted_reeb_is_tangent (a b : ℝ) (p : ActualUnitSphere) :
    IsActualSphereTangent p (weightedReebField a b p) := by
  simp only [actual_sphere_tangent_iff_orthogonal,PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply]
  change p.1 0 * (-2*a*p.1 1) + p.1 1 * (2*a*p.1 0) +
    p.1 2 * (-2*b*p.1 3) + p.1 3 * (2*b*p.1 2) = 0
  ring

theorem weighted_unscaled_contact_speed (a b : ℝ) (p : Ambient) :
    weightedOriginalAmbientCov p (weightedReebAmbient a b p) = weightedRadius a b p := by
  rw [weighted_original_ambient_cov_value,weighted_bilinear_value]
  change (p 0*(2*a*p 0)-p 1*(-2*a*p 1)+(p 2*(2*b*p 2)-p 3*(-2*b*p 3)))/2 = _
  unfold weightedRadius
  ring

theorem weighted_reeb_has_positive_unscaled_contact_value {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p : ActualUnitSphere) : 0 < originalContactValue p (weightedReebField a b p) := by
  rw [← weighted_original_ambient_cov_restricts,weightedReebField,weighted_unscaled_contact_speed]
  exact weighted_sphere_radius_pos ha hb p

theorem weighted_reeb_normalization {a b : ℝ} (ha : 0<a) (hb : 0<b) (p : ActualUnitSphere) :
    weightedContactValue a b p (weightedReebField a b p) = 1 := by
  rw [weighted_contact_value_exact,← weighted_original_ambient_cov_restricts,
    weightedReebField,weighted_unscaled_contact_speed]
  exact div_self (weighted_sphere_radius_pos ha hb p).ne'

theorem weighted_reeb_contracts_true_ambient_exterior (a b : ℝ) (p v : Ambient)
    (hp : weightedRadius a b p ≠ 0) :
    weightedAmbientExterior a b p (weightedReebAmbient a b p) v = 0 := by
  have hc : weightedBilinear (weightedReebAmbient a b p) v =
      - weightedRadiusDerivative a b p v := by
    rw [weighted_bilinear_value,weighted_radius_derivative_value]
    change (-2*a*p 1)*v 1-(2*a*p 0)*v 0+((-2*b*p 3)*v 3-(2*b*p 2)*v 2) = _
    ring
  have hh : weightedRadiusDerivative a b p (weightedReebAmbient a b p) = 0 := by
    rw [weighted_radius_derivative_value]
    change 2*a*(p 0*(-2*a*p 1)+p 1*(2*a*p 0)) +
      2*b*(p 2*(-2*b*p 3)+p 3*(2*b*p 2)) = 0
    ring
  rw [weighted_ambient_exterior_exact a b p _ v hp, hc, hh,
    weighted_unscaled_contact_speed]
  field_simp
  ring

theorem weighted_horizontal_J (p : ActualUnitSphere) (u : Ambient)
    (ht : IsActualSphereTangent p u) (hu : originalContactValue p u = 0) :
    IsActualSphereTangent p (originalRotation u) ∧ originalContactValue p (originalRotation u) = 0 := by
  simp only [actual_sphere_tangent_iff_orthogonal,PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply] at ht ⊢
  unfold originalContactValue at hu ⊢
  change p.1 0*(-u 1)+p.1 1*u 0+p.1 2*(-u 3)+p.1 3*u 2 = 0 ∧
    (p.1 0*u 0-p.1 1*(-u 1)+(p.1 2*u 2-p.1 3*(-u 3)))/2 = 0
  constructor
  · linarith only [hu]
  · linarith only [ht]

theorem weighted_exterior_of_horizontal_J {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p : ActualUnitSphere) (u : Ambient) (ht : IsActualSphereTangent p u)
    (hu : originalContactValue p u = 0) :
    weightedAmbientExterior a b p.1 u (originalRotation u) =
      ‖u‖^2 / weightedRadius a b p.1 := by
  have hJ := (weighted_horizontal_J p u ht hu).2
  rw [weighted_ambient_exterior_exact a b p.1 u _ (weighted_sphere_radius_pos ha hb p).ne',
    weighted_original_ambient_cov_restricts,weighted_original_ambient_cov_restricts,hu,hJ,
    weighted_bilinear_value,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  change (weightedRadius a b p.1)⁻¹ *
    (u 0*u 0-u 1*(-u 1)+(u 2*u 2-u 3*(-u 3))) -
      (weightedRadius a b p.1)⁻¹^2 *
        (weightedRadiusDerivative a b p.1 u * 0 -
          weightedRadiusDerivative a b p.1 (originalRotation u)*0) = _
  rw [div_eq_mul_inv]
  ring

def weightedHorizontalWitness (p : Ambient) : Ambient := !₂[-p 2,p 3,p 0,-p 1]

theorem weighted_sphere_has_explicit_positive_contact_frame {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p : ActualUnitSphere) :
    let u := weightedHorizontalWitness p.1
    let j := originalRotation u
    IsActualSphereTangent p u ∧ IsActualSphereTangent p j ∧
      weightedContactValue a b p u = 0 ∧ weightedContactValue a b p j = 0 ∧
      weightedContactValue a b p (weightedReebField a b p) = 1 ∧
      weightedAmbientExterior a b p.1 u j = (weightedRadius a b p.1)⁻¹ ∧
      0 < weightedAmbientExterior a b p.1 u j := by
  let u := weightedHorizontalWitness p.1
  have ht : IsActualSphereTangent p u := by
    simp only [actual_sphere_tangent_iff_orthogonal,PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply]
    change p.1 0*(-p.1 2)+p.1 1*p.1 3+p.1 2*p.1 0+p.1 3*(-p.1 1)=0
    ring
  have hu : originalContactValue p u = 0 := by
    change (p.1 0*p.1 3-p.1 1*(-p.1 2)+(p.1 2*(-p.1 1)-p.1 3*p.1 0))/2=0
    ring
  have hN : ‖u‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
    change (-p.1 2)^2+(p.1 3)^2+(p.1 0)^2+(-p.1 1)^2=1
    rw [neg_sq,neg_sq]
    linarith only [weighted_sphere_sum_squares p]
  have hJ := weighted_horizontal_J p u ht hu
  have hE := weighted_exterior_of_horizontal_J ha hb p u ht hu
  rw [hN,one_div] at hE
  exact ⟨ht,hJ.1,(weighted_contact_same_kernel ha hb p u).2 hu,
    (weighted_contact_same_kernel ha hb p (originalRotation u)).2 hJ.2,
    weighted_reeb_normalization ha hb p,hE,hE.symm ▸ inv_pos.mpr (weighted_sphere_radius_pos ha hb p)⟩

theorem weighted_contact_has_unique_reeb_on_actual_tangent {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (p : ActualUnitSphere) :
    ∃! r : Ambient, IsActualSphereTangent p r ∧ weightedContactValue a b p r = 1 ∧
      ∀ v : Ambient, IsActualSphereTangent p v → weightedAmbientExterior a b p.1 r v = 0 := by
  refine ⟨weightedReebField a b p,⟨weighted_reeb_is_tangent a b p,
    weighted_reeb_normalization ha hb p,
    fun v _ => weighted_reeb_contracts_true_ambient_exterior a b p.1 v
      (weighted_sphere_radius_pos ha hb p).ne'⟩,?_⟩
  rintro r ⟨ht,hn,h₀⟩
  let R := weightedReebField a b p
  let w := r-R
  have hw : IsActualSphereTangent p w := by
    rw [actual_sphere_tangent_iff_orthogonal] at ht ⊢
    rw [inner_sub_right, ht,
      (actual_sphere_tangent_iff_orthogonal p R).1 (weighted_reeb_is_tangent a b p), sub_self]
  have hz : weightedContactValue a b p w = 0 := by
    change weightedAmbientCov a b p.1 (r-R)=0
    rw [map_sub]
    change weightedContactValue a b p r - weightedContactValue a b p R=0
    rw [hn,weighted_reeb_normalization ha hb p,sub_self]
  have hzi := (weighted_contact_same_kernel ha hb p w).1 hz
  have hv := (weighted_horizontal_J p w hw hzi).1
  have h := weighted_exterior_of_horizontal_J ha hb p w hw hzi
  have h' : weightedAmbientExterior a b p.1 w (originalRotation w) = 0 := by
    have c := h₀ (originalRotation w) hv
    have e := weighted_reeb_contracts_true_ambient_exterior a b p.1 (originalRotation w)
      (weighted_sphere_radius_pos ha hb p).ne'
    change weightedAmbientExterior a b p.1 R (originalRotation w)=0 at e
    unfold weightedAmbientExterior at *
    change fderiv ℝ (weightedAmbientCov a b) p.1 (r-R) (originalRotation w) -
      fderiv ℝ (weightedAmbientCov a b) p.1 (originalRotation w) (r-R) = 0
    rw [map_sub,map_sub,sub_apply]
    linarith only [c,e]
  rw [h,div_eq_zero_iff,or_iff_left (weighted_sphere_radius_pos ha hb p).ne',
    pow_eq_zero_iff (by decide : (2:ℕ)≠0),norm_eq_zero,sub_eq_zero] at h'
  exact h'

#print axioms weighted_radius_hasFDerivAt
#print axioms weighted_sphere_radius_pos
#print axioms weighted_contact_value_exact
#print axioms weighted_contact_same_kernel
#print axioms weighted_ambient_cov_smooth_at
#print axioms weighted_ambient_exterior_exact
#print axioms weighted_reeb_has_positive_unscaled_contact_value
#print axioms weighted_reeb_normalization
#print axioms weighted_reeb_contracts_true_ambient_exterior
#print axioms weighted_exterior_of_horizontal_J
#print axioms weighted_sphere_has_explicit_positive_contact_frame
#print axioms weighted_contact_has_unique_reeb_on_actual_tangent

end CannasHarness.Smooth.Ch11WeightedHopf
