import CannasHarness.Chapter11WeightedHopfActualContact
import CannasHarness.Chapter11ActualS3StereographicCharts
import CannasHarness.Chapter11ActualS3SignedExteriorChain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! True pullback of the weighted ambient covector to either actual
stereographic S³ chart. Genuine derivatives, tangent image and signed
Hessian cancellation certify the actual chart contact data. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
namespace CannasHarness.Smooth.Ch11WeightedHopf
open Ch11OriginalHopfPositive Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff InnerProductSpace

def weightedStereoCov (a b s : ℝ) (x : X3) : Cov :=
  (weightedAmbientCov a b (actualStereoFromAmbient s x)).comp
    (fderiv ℝ (actualStereoFromAmbient s) x)

theorem weighted_stereo_cov_smooth {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (s : ℝ) (hs : s^2=1) : ContDiff ℝ ∞ (weightedStereoCov a b s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hh := weighted_ambient_cov_smooth_at a b (actualStereoFromAmbient s x)
    (weighted_sphere_radius_pos ha hb (actualStereoFrom s hs x)).ne'
  have hf := (actual_stereo_from_ambient_smooth s).contDiffAt (x:=x)
  exact (hh.comp x hf).clm_comp (hf.fderiv_right (by simp))

theorem weighted_stereo_fderiv_is_actual_tangent (s : ℝ) (hs : s^2=1) (x u : X3) :
    IsActualSphereTangent (actualStereoFrom s hs x)
      (fderiv ℝ (actualStereoFromAmbient s) x u) := by
  have h := ((actual_radius_squared_derivative (actualStereoFromAmbient s x)).comp x
    (((actual_stereo_from_ambient_smooth s).contDiffAt (x:=x)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hc : actualSquaredRadius ∘ actualStereoFromAmbient s = fun _ : X3 => (1:ℝ) := by
    funext y
    exact actual_stereo_from_sq_sphere s hs y
  rw [hc,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv] at h
  have h' := congrArg (fun L : X3 →L[ℝ] ℝ => L u) h.symm
  change actualRadialDerivative (actualStereoFromAmbient s x)
    (fderiv ℝ (actualStereoFromAmbient s) x u)=0 at h'
  unfold IsActualSphereTangent
  rw [(actual_radius_squared_derivative (actualStereoFrom s hs x).1).fderiv]
  exact h'

theorem weighted_stereo_to_from_true_fderiv_left_inverse (s : ℝ) (hs : s^2=1) (x : X3) :
    (fderiv ℝ (actualStereoAmbient s) (actualStereoFromAmbient s x)).comp
      (fderiv ℝ (actualStereoFromAmbient s) x) = ContinuousLinearMap.id ℝ X3 := by
  have hd : 1-s*actualHeight (actualStereoFromAmbient s x) ≠ 0 :=
    (actual_pole_domain_characterization s hs (actualStereoFrom s hs x)).mp
      (actual_stereo_from_avoids_pole s hs x)
  have ho : IsOpen {p : Ambient | 1-s*actualHeight p ≠ 0} :=
    (isOpen_ne : IsOpen {t : ℝ | t ≠ 0}).preimage
      (continuous_const.sub (continuous_const.mul actualHeight.continuous))
  have hD : DifferentiableAt ℝ (actualStereoAmbient s) (actualStereoFromAmbient s x) :=
    ((actual_stereo_ambient_smooth s).contDiffAt (ho.mem_nhds hd)).differentiableAt (by simp)
  have hF := (((actual_stereo_from_ambient_smooth s).contDiffAt (x:=x)).differentiableAt
    (by simp) (x:=x)).hasFDerivAt
  have h := (hD.hasFDerivAt.comp x hF).fderiv
  have he : actualStereoAmbient s ∘ actualStereoFromAmbient s = (id : X3 → X3) :=
    funext (actual_stereo_to_from s hs)
  rw [he,fderiv_id] at h
  exact h.symm

theorem weighted_stereo_jet_image_is_entire_actual_tangent
    (s : ℝ) (hs : s^2=1) (x : X3) (v : Ambient) :
    (∃ u : X3, fderiv ℝ (actualStereoFromAmbient s) x u=v) ↔
      IsActualSphereTangent (actualStereoFrom s hs x) v := by
  let D := (fderiv ℝ (actualStereoFromAmbient s) x).toLinearMap
  let p := actualStereoFrom s hs x
  let L := (actualRadialDerivative p.1).toLinearMap
  have hInj : Function.Injective D := by
    intro u w h
    have hL := weighted_stereo_to_from_true_fderiv_left_inverse s hs x
    have e (z : X3) : fderiv ℝ (actualStereoAmbient s) p.1 (D z) = z :=
      congrArg (fun A : X3 →L[ℝ] X3 => A z) hL
    exact (e u).symm.trans ((congrArg (fderiv ℝ (actualStereoAmbient s) p.1) h).trans (e w))
  have hRD : Module.finrank ℝ (LinearMap.range D) = 3 := by
    rw [LinearMap.finrank_range_of_inj hInj]
    change Module.finrank ℝ (Fin 3 → ℝ) = 3
    simp
  have hSurj : Function.Surjective L := by
    intro c
    refine ⟨(c/2) • p.1,?_⟩
    change actualRadialDerivative p.1 ((c/2) • p.1)=c
    rw [map_smul,actual_radial_linear_apply,real_inner_self_eq_norm_sq,actual_unit_sphere_norm]
    change (c/2)*(2*(1:ℝ)^2)=c
    ring
  have hKL : Module.finrank ℝ (LinearMap.ker L)=3 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hSurj,finrank_top,Module.finrank_self,finrank_euclideanSpace_fin] at h
    omega
  have hIncl : LinearMap.range D ≤ LinearMap.ker L := by
    rintro _ ⟨u,rfl⟩
    have ht := weighted_stereo_fderiv_is_actual_tangent s hs x u
    unfold IsActualSphereTangent at ht
    rw [(actual_radius_squared_derivative p.1).fderiv] at ht
    exact ht
  have hEq : LinearMap.range D = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_le hIncl (by rw [hKL,hRD])
  change v∈LinearMap.range D ↔ _
  rw [hEq]
  unfold IsActualSphereTangent
  rw [(actual_radius_squared_derivative p.1).fderiv]
  rfl

theorem weighted_stereo_exterior_is_true_signed_pullback {a b : ℝ}
    (ha : 0<a) (hb : 0<b) (s : ℝ) (hs : s^2=1) (x u v : X3) :
    actualCoordinateExterior (weightedStereoCov a b s) x ![u,v] =
      weightedAmbientExterior a b (actualStereoFromAmbient s x)
        (fderiv ℝ (actualStereoFromAmbient s) x u) (fderiv ℝ (actualStereoFromAmbient s) x v) := by
  let F := actualStereoFromAmbient s
  let A := weightedAmbientCov a b
  have hF : ContDiffAt ℝ 2 F x := (actual_stereo_from_ambient_smooth s).contDiffAt.of_le (by
    change ((2:ℕ∞):ℕ∞ω) ≤ ((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hdF := hF.differentiableAt (by decide : (2:ℕ∞ω) ≠ 0)
  have ddF := (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hA : DifferentiableAt ℝ A (F x) :=
    (weighted_ambient_cov_smooth_at a b (F x)
      (weighted_sphere_radius_pos ha hb (actualStereoFrom s hs x)).ne').differentiableAt (by simp)
  have hd := ((hA.hasFDerivAt.comp x hdF.hasFDerivAt).clm_comp ddF.hasFDerivAt).fderiv
  have hd' : fderiv ℝ (weightedStereoCov a b s) x =
      fderiv ℝ (fun y => ((A ∘ F) y).comp (fderiv ℝ F y)) x := rfl
  rw [actual_coordinate_exterior_on_slots ((weighted_stereo_cov_smooth ha hb s hs).contDiffAt.differentiableAt
    (by simp)),hd',hd]
  change A (F x) (fderiv ℝ (fderiv ℝ F) x u v) +
      fderiv ℝ A (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) -
    (A (F x) (fderiv ℝ (fderiv ℝ F) x v u) +
      fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x u)) = _
  rw [(hF.isSymmSndFDerivAt (by simp)).eq u v]
  unfold weightedAmbientExterior
  change _ = fderiv ℝ A (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) -
    fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x u)
  ring

theorem weighted_stereo_actual_contact_and_reeb {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (s : ℝ) (hs : s^2=1) (x : X3) :
    ∃ r u v : X3,
      fderiv ℝ (actualStereoFromAmbient s) x r = weightedReebField a b (actualStereoFrom s hs x) ∧
      weightedStereoCov a b s x r = 1 ∧
      weightedStereoCov a b s x u = 0 ∧ weightedStereoCov a b s x v = 0 ∧
      0 < actualCoordinateExterior (weightedStereoCov a b s) x ![u,v] ∧
      ∀ w : X3, actualCoordinateExterior (weightedStereoCov a b s) x ![r,w]=0 := by
  let p := actualStereoFrom s hs x
  let U := weightedHorizontalWitness p.1
  obtain ⟨hU,hV,hA,hB,hN,_,hP⟩ := weighted_sphere_has_explicit_positive_contact_frame ha hb p
  have hT := weighted_stereo_jet_image_is_entire_actual_tangent s hs x
  obtain ⟨r,hr⟩ := (hT _).2 (weighted_reeb_is_tangent a b p)
  obtain ⟨u,hu⟩ := (hT U).2 hU
  obtain ⟨v,hv⟩ := (hT (originalRotation U)).2 hV
  refine ⟨r,u,v,hr,?_,?_,?_,?_,?_⟩
  · change weightedAmbientCov a b p.1 (fderiv ℝ (actualStereoFromAmbient s) x r) = 1
    exact hr.symm ▸ hN
  · change weightedAmbientCov a b p.1 (fderiv ℝ (actualStereoFromAmbient s) x u) = 0
    exact hu.symm ▸ hA
  · change weightedAmbientCov a b p.1 (fderiv ℝ (actualStereoFromAmbient s) x v) = 0
    exact hv.symm ▸ hB
  · rw [weighted_stereo_exterior_is_true_signed_pullback ha hb s hs,hu,hv]
    exact hP
  · intro w
    rw [weighted_stereo_exterior_is_true_signed_pullback ha hb s hs,hr]
    exact weighted_reeb_contracts_true_ambient_exterior a b p.1 _
      (weighted_sphere_radius_pos ha hb p).ne'

#print axioms weighted_stereo_cov_smooth
#print axioms weighted_stereo_jet_image_is_entire_actual_tangent
#print axioms weighted_stereo_exterior_is_true_signed_pullback
#print axioms weighted_stereo_actual_contact_and_reeb
end CannasHarness.Smooth.Ch11WeightedHopf
