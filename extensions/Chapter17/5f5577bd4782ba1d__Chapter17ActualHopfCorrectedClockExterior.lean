import CannasHarness.Chapter17ActualHopfCorrectedClockPrimitive
import CannasHarness.Chapter17ActualHopfClockZeroSliceNativePrimitive

/-! On every true clock sheet the corrected one-covector has the whole
signed original two-tensor, not merely the spatial curl. The mixed
time derivative is the genuine beta, the spatial difference uses the
actual initial-sphere primitive, and the scalar gradient contributes
nothing by the true Hessian symmetry. Trace compatibility is explicit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3350000

noncomputable section
open Function
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates (actualStereoSwitch)
open Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def hopfClockSignedExteriorOne (A : HopfClockPlane → HopfClockCovector)
    (p : HopfClockPlane) : HopfClockBilinear :=
  fderiv ℝ A p - (fderiv ℝ A p).flip

theorem hopfClockSignedExteriorOne_slots (A : HopfClockPlane → HopfClockCovector)
    (p u v : HopfClockPlane) :
    hopfClockSignedExteriorOne A p u v = fderiv ℝ A p u v - fderiv ℝ A p v u := rfl

private theorem clock_time_slice (t : ℝ) (x : X3) :
    HasDerivAt (fun z => (z,x)) hopfClockTime t := by
  simpa only [hopfClockTime,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] using
    ((ContinuousLinearMap.inl ℝ ℝ X3).hasFDerivAt (x:=t)).hasDerivAt.add_const ((0:ℝ),x)

private theorem clock_space_slice (t : ℝ) (x : X3) :
    HasFDerivAt (fun y => (t,y)) hopfClockVertical x := by
  simpa only [hopfClockVertical,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
    ((ContinuousLinearMap.inr ℝ ℝ X3).hasFDerivAt (x:=x)).add_const (t,(0:X3))

private theorem clock_vector_sum (a : ℝ) (u : X3) :
    ((a,u) : HopfClockPlane) = a • hopfClockTime + (0,u) := by
  simp [hopfClockTime,Prod.smul_mk]

private theorem hopfClockSkewBilinear_mixed_and_vertical {B : HopfClockBilinear}
    (h : ∀ u v, B u v = -B v u) (a b : ℝ) (u v : X3) :
    B (a,u) (b,v) =
      a * B (1,0) (0,v) - b * B (1,0) (0,u) + B (0,u) (0,v) := by
  have hz : B (1,0) (1,0) = 0 := by linarith only [h (1,0) (1,0)]
  calc
    B (a,u) (b,v) =
        a * (b * B (1,0) (1,0) + B (1,0) (0,v)) +
          (b * B (0,u) (1,0) + B (0,u) (0,v)) := by
      conv_lhs => rw [clock_vector_sum a u,clock_vector_sum b v]
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hopfClockTime]
      ring
    _ = _ := by rw [hz,h (0,u) (1,0)]; ring

theorem hopfClockUncorrectedOne_signed_exterior {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F)
    (hk : ∀ p u v, F p u v = -F p v u)
    {α : X3 → HopfSpatialCovector} (hα : ContDiff ℝ ∞ α)
    (hα0 : ∀ x u v,
      fderiv ℝ α x u v - fderiv ℝ α x v u = F (0,x) (0,u) (0,v)) :
    hopfClockSignedExteriorOne (hopfClockUncorrectedOne F α) = F := by
  funext p
  obtain ⟨t,x⟩ := p
  let K (q : HopfClockPlane) := α q.2 + hopfSignedClockPrimitive F q
  let D := fderiv ℝ K (t,x)
  have hK : ContDiff ℝ ∞ K :=
    (hα.comp contDiff_snd).add (hopfSignedClockPrimitive_contDiff hF)
  have hD : HasFDerivAt K D (t,x) := (hK.differentiable (by simp) (t,x)).hasFDerivAt
  have hTime : D (1,0) = hopfClockMixedTensor F (x,t) := by
    have h₁ := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=HopfClockPlane) (E:=HopfSpatialCovector)
      (l:=K) (l':=D) (f:=fun z => (z,x)) (f':=hopfClockTime) t hD (clock_time_slice t x)
    have h₂ := (hopfSignedClockPrimitive_hasDerivAt hF t x).const_add (α x)
    exact h₁.unique h₂
  have hDZ :
      fderiv ℝ (fun y : X3 => α y + hopfSignedClockPrimitive F (t,y)) x =
        D.comp hopfClockVertical :=
    (HasFDerivAt.comp (𝕜:=ℝ) (E:=X3) (F:=HopfClockPlane) (G:=HopfSpatialCovector)
      (f:=fun y => (t,y)) (f':=hopfClockVertical) (g:=K) (g':=D) x hD (clock_space_slice t x)).fderiv
  have hL0 : ContDiff ℝ ∞ (fun y : X3 => hopfSignedClockPrimitive F (t,y)) :=
    (hopfSignedClockPrimitive_contDiff hF).comp (contDiff_const.prodMk contDiff_id)
  have hAdd := ((hα.differentiable (by simp) x).hasFDerivAt.fun_add
    (hL0.differentiable (by simp) x).hasFDerivAt).fderiv
  have hSpatial (u v : X3) : D (0,u) v - D (0,v) u = F (t,x) (0,u) (0,v) := by
    have hS (r z : X3) :
        D (0,r) z = fderiv ℝ α x r z +
          fderiv ℝ (fun y : X3 => hopfSignedClockPrimitive F (t,y)) x r z := by
      have h := congrArg (fun T : X3 →L[ℝ] HopfSpatialCovector => T r z) (hDZ.symm.trans hAdd)
      exact h
    rw [hS,hS]
    have hp := hopfSignedClockPrimitive_spatial_endpoint hF hC t x u v
    linarith only [hp,hα0 x u v]
  have hDec (r : ℝ) (u : X3) : D (r,u) = r • D (1,0) + D (0,u) := by
    conv_lhs => rw [clock_vector_sum r u]
    rw [map_add,map_smul]
    rfl
  have hCL := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfSpatialCovector)
    (F:=HopfClockCovector) (x:=K (t,x)) hopfClockSpatialLift
  have hOuter : HasFDerivAt (hopfClockUncorrectedOne F α) (hopfClockSpatialLift.comp D) (t,x) :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=HopfClockPlane) (F:=HopfSpatialCovector) (G:=HopfClockCovector)
      (f:=K) (f':=D) (g:=hopfClockSpatialLift) (g':=hopfClockSpatialLift) (t,x) hCL hD
  apply ContinuousLinearMap.ext
  rintro ⟨a,u⟩
  apply ContinuousLinearMap.ext
  rintro ⟨b,v⟩
  rw [hopfClockSignedExteriorOne_slots,hOuter.fderiv]
  change D (a,u) v - D (b,v) u = F (t,x) (a,u) (b,v)
  rw [hDec a u,hDec b v,hTime,hopfClockSkewBilinear_mixed_and_vertical (hk (t,x))]
  simp only [add_apply,smul_apply,smul_eq_mul,hopfClockMixedTensor_apply]
  linarith only [hSpatial u v]

theorem hopfClockCorrectedOne_signed_exterior {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F)
    (hk : ∀ p u v, F p u v = -F p v u)
    {α : X3 → HopfSpatialCovector} (hα : ContDiff ℝ ∞ α)
    (hα0 : ∀ x u v,
      fderiv ℝ α x u v - fderiv ℝ α x v u = F (0,x) (0,u) (0,v))
    {f : X3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : ∀ x, HasFDerivAt f (hopfMixedPeriod F x) x) :
    hopfClockSignedExteriorOne (hopfClockCorrectedOne F α f) = F := by
  let G (p : HopfClockPlane) := p.1 * f p.2
  let A := hopfClockUncorrectedOne F α
  have hg : ContDiff ℝ ∞ G := contDiff_fst.mul (hf.comp contDiff_snd)
  have he : hopfClockCorrectedOne F α f = fun p => A p - fderiv ℝ G p := by
    funext p
    exact hopfClockCorrectedOne_eq_exact_correction α f hdf p.1 p.2
  have hA := hopfClockUncorrectedOne_contDiff hF hα
  have hD : ContDiff ℝ ∞ (fderiv ℝ G) := hg.fderiv_right (by simp)
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h₂ : ContDiffAt ℝ 2 G p := contDiffAt_infty.1 hg.contDiffAt 2
  have hs := h₂.isSymmSndFDerivAt (by simp)
  have hd := ((hA.differentiable (by simp) p).hasFDerivAt.fun_sub
    (hD.differentiable (by simp) p).hasFDerivAt).fderiv
  have hr := congrArg (fun H : HopfClockPlane → HopfClockBilinear => H p u v)
    (hopfClockUncorrectedOne_signed_exterior hF hC hk hα hα0)
  rw [hopfClockSignedExteriorOne_slots,he,hd]
  change (fderiv ℝ A p u v - fderiv ℝ (fderiv ℝ G) p u v) -
    (fderiv ℝ A p v u - fderiv ℝ (fderiv ℝ G) p v u) = F p u v
  change fderiv ℝ A p u v - fderiv ℝ A p v u = F p u v at hr
  linarith only [hr,hs.eq u v]

theorem hopfActualCorrectedClock_signed_exterior_in_every_actual_chart
    (Ω : HopfProductNativeBilinearField) (hk : HopfNativeFiberSkew Ω)
    (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ) (hf : HopfActualPeriodScalarTrace Ω f)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) :
    hopfClockSignedExteriorOne (hopfClockCorrectedOne (hopfClockPullback Ω s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs)) =
      hopfClockPullback Ω s hs :=
  hopfClockCorrectedOne_signed_exterior hF hC (hopfClockPullback_skew Ω hk s hs)
    (A.chart_smooth s hs) (A.true_signed_exterior s hs) (hf s hs).1 (hf s hs).2

theorem hopfActualCorrectedClock_stereo_with_common_native_inputs
    (Ω : HopfProductNativeBilinearField) (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) (p : HopfClockPlane) (hp : p.2 ≠ 0) :
    hopfClockCorrectedOne (hopfClockPullback Ω s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs) p =
    (hopfClockCorrectedOne (hopfClockPullback Ω (-s) ht)
      (actualS3NativeCovectorPullback A.α (-s) ht) (hopfClockScalarTrace f (-s) ht)
      (hopfClockStereoSwitch s hs ht p)).comp (fderiv ℝ (hopfClockStereoSwitch s hs ht) p) :=
  hopfActualClockCorrectedOne_stereo_covariance Ω s hs ht hN hS
    (actualS3NativeCovectorPullback A.α s hs) (actualS3NativeCovectorPullback A.α (-s) ht)
    (hopfClockScalarTrace f s hs) (hopfClockScalarTrace f (-s) ht) p hp
    (A.true_chart_covariance s hs ht p.2 hp) (hopfClockScalarTrace_stereo_agreement f s hs ht p.2 hp)

#print axioms hopfClockSignedExteriorOne_slots
#print axioms hopfClockUncorrectedOne_signed_exterior
#print axioms hopfClockCorrectedOne_signed_exterior
#print axioms hopfActualCorrectedClock_signed_exterior_in_every_actual_chart
#print axioms hopfActualCorrectedClock_stereo_with_common_native_inputs
end CannasHarness.Ch17ActualHopf
