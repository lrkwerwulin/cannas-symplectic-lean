import CannasHarness.Chapter17ActualHopfSignedMixedPeriod

/-! Signed primitive for every real time in the exact Hopf temporal chart.
The parameterized mesh is t times the same normalized mesh along r ↦ t*r.
For the spatial curl we prove the precise rescaling law and reuse the
accepted unit-interval identity. The temporal derivative differentiates
the actual mesh limit and uses the endpoint of r ↦ r*β(x,t*r). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 75000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo (X3)
open Smooth.Ch11ActualRadialMesh
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def hopfSignedClockIntegrand (F : HopfClockPlane → HopfClockBilinear)
    (q : HopfClockPlane × ℝ) : HopfSpatialCovector :=
  q.1.1 • hopfClockMixedTensor F (q.1.2,q.1.1*q.2)

def hopfSignedClockPrimitive (F : HopfClockPlane → HopfClockBilinear) :
    HopfClockPlane → HopfSpatialCovector :=
  jointMeshLimit (hopfSignedClockIntegrand F)

theorem hopfSignedClockIntegrand_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hopfSignedClockIntegrand F) := by
  have ht : ContDiff ℝ ∞ (fun q : HopfClockPlane × ℝ => q.1.1) := contDiff_fst.fst
  have hx : ContDiff ℝ ∞ (fun q : HopfClockPlane × ℝ => q.1.2) := contDiff_fst.snd
  have hr : ContDiff ℝ ∞ (fun q : HopfClockPlane × ℝ => q.2) := contDiff_snd
  exact ht.smul ((hopfClockMixedTensor_contDiff hF).comp (hx.prodMk (ht.mul hr)))

theorem hopfSignedClockPrimitive_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hopfSignedClockPrimitive F) :=
  actual_joint_mesh_limit_smooth (hopfSignedClockIntegrand_contDiff hF)

private theorem hopfJointMesh_point_limit {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : V × ℝ → E} (hG : Continuous G) (x : V) :
    Tendsto (fun n : ℕ => meshAverage (fun r => G (x,r)) (n+1))
      atTop (𝓝 (jointMeshLimit G x)) :=
  (actual_joint_mesh_limit_uniform_on_compact (isCompact_singleton : IsCompact ({x} : Set V))
    hG.continuousOn).tendsto_at (mem_singleton x)

theorem hopfSignedClockPrimitive_apply_tendsto {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x v : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun r => t * F (t*r,x) (1,0) (0,v)) (n+1))
      atTop (𝓝 (hopfSignedClockPrimitive F (t,x) v)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have h := L.continuous.continuousAt.tendsto.comp
    (hopfJointMesh_point_limit (hopfSignedClockIntegrand_contDiff hF).continuous (t,x))
  change Tendsto (fun n : ℕ => L (meshAverage
    (fun r => hopfSignedClockIntegrand F ((t,x),r)) (n+1))) atTop
      (𝓝 (hopfSignedClockPrimitive F (t,x) v)) at h
  simpa only [L,meshAverage,map_smul,map_sum,hopfSignedClockIntegrand,
    ContinuousLinearMap.apply_apply,smul_apply,smul_eq_mul,
    hopfClockMixedTensor_apply] using h

theorem hopfSignedClockPrimitive_zero {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (x : X3) : hopfSignedClockPrimitive F (0,x) = 0 := by
  ext v
  have h := hopfSignedClockPrimitive_apply_tendsto hF 0 x v
  simp only [zero_mul,meshAverage,Finset.sum_const_zero,smul_zero] at h
  simpa only [zero_apply] using tendsto_nhds_unique h tendsto_const_nhds

theorem hopfSignedClockPrimitive_one {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (x : X3) : hopfSignedClockPrimitive F (1,x) = hopfMixedPeriod F x := by
  ext v
  have h := hopfSignedClockPrimitive_apply_tendsto hF 1 x v
  simp only [one_mul] at h
  exact tendsto_nhds_unique h (hopfMixedPeriod_apply_tendsto hF x v)

private theorem hopfClockTimeSlice_hasDerivAt (x : X3) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (z,x)) hopfClockTime t := by
  simpa only [hopfClockTime,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] using
    ((ContinuousLinearMap.inl ℝ ℝ X3).hasFDerivAt (x:=t)).hasDerivAt.add_const ((0:ℝ),x)

private def hopfClockMixedTimeJet (F : HopfClockPlane → HopfClockBilinear)
    (p : HopfClockPlane) : HopfSpatialCovector :=
  hopfClockMixedReadout (fderiv ℝ F p hopfClockTime)

private theorem hopfClockMixedTimeJet_continuous {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : Continuous (hopfClockMixedTimeJet F) :=
  hopfClockMixedReadout.continuous.comp ((hF.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk continuous_const))

private theorem hopfClockMixed_hasDerivAt {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : X3) :
    HasDerivAt (fun z => hopfClockMixedTensor F (x,z)) (hopfClockMixedTimeJet F (t,x)) t := by
  have hD : HasFDerivAt F (fderiv ℝ F (t,x)) (t,x) :=
    (hF.differentiable (by simp) (t,x)).hasFDerivAt
  have h := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=HopfClockPlane) (E:=HopfClockBilinear)
    (l:=F) (l':=fderiv ℝ F (t,x)) (f:=fun z => (z,x)) (f':=hopfClockTime)
    t hD (hopfClockTimeSlice_hasDerivAt x t)
  have hL := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfClockBilinear)
    (F:=HopfSpatialCovector) (x:=F (t,x)) hopfClockMixedReadout
  have H := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=HopfClockBilinear) (E:=HopfSpatialCovector)
    (l:=hopfClockMixedReadout) (l':=hopfClockMixedReadout)
    (f:=F ∘ fun z => (z,x)) (f':=fderiv ℝ F (t,x) hopfClockTime) t hL h
  change HasDerivAt (fun z => hopfClockMixedTensor F (x,z)) (hopfClockMixedTimeJet F (t,x)) t at H
  exact H

private def hopfClockScaledJet (F : HopfClockPlane → HopfClockBilinear)
    (q : HopfClockPlane × ℝ) : HopfSpatialCovector :=
  (q.1.1*q.2) • hopfClockMixedTimeJet F (q.1.1*q.2,q.1.2) +
    hopfClockMixedTensor F (q.1.2,q.1.1*q.2)

private theorem hopfClockScaledJet_continuous {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : Continuous (hopfClockScaledJet F) := by
  have htr : Continuous (fun q : HopfClockPlane × ℝ => q.1.1*q.2) :=
    (continuous_fst.comp continuous_fst).mul continuous_snd
  have hx : Continuous (fun q : HopfClockPlane × ℝ => q.1.2) :=
    continuous_snd.comp continuous_fst
  exact (htr.smul ((hopfClockMixedTimeJet_continuous hF).comp (htr.prodMk hx))).add
    ((hopfClockMixedTensor_contDiff hF).continuous.comp (hx.prodMk htr))

private theorem hopfClockScaledJet_in_time {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t r : ℝ) (x : X3) :
    HasDerivAt (fun z => hopfSignedClockIntegrand F ((z,x),r))
      (hopfClockScaledJet F ((t,x),r)) t := by
  have h := (hopfClockMixed_hasDerivAt hF (t*r) x).scomp t ((hasDerivAt_id' t).mul_const r)
  simpa only [hopfSignedClockIntegrand,hopfClockScaledJet,Function.comp_apply,
    one_mul,one_smul,smul_smul] using (hasDerivAt_id' t).fun_smul h

private theorem hopfClockScaledJet_in_mesh {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t r : ℝ) (x : X3) :
    HasDerivAt (fun z => z • hopfClockMixedTensor F (x,t*z))
      (hopfClockScaledJet F ((t,x),r)) r := by
  have h := (hopfClockMixed_hasDerivAt hF (t*r) x).scomp r
    ((hasDerivAt_id' r).const_mul t)
  simpa only [hopfClockScaledJet,Function.comp_apply,mul_one,one_smul,
    smul_smul,mul_comm r t] using (hasDerivAt_id' r).fun_smul h

theorem hopfSignedClockPrimitive_hasDerivAt {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : X3) :
    HasDerivAt (fun z => hopfSignedClockPrimitive F (z,x))
      (hopfClockMixedTensor F (x,t)) t := by
  let G := hopfSignedClockIntegrand F
  let D := jointMeshSpatialDerivative G
  let e := ContinuousLinearMap.apply ℝ HopfSpatialCovector hopfClockTime
  have hG := hopfSignedClockIntegrand_contDiff hF
  have hD : Continuous D :=
    (show ContDiff ℝ 0 D from actual_jointMeshSpatialDerivative_contDiff hG (by simp)).continuous
  have h := (actual_joint_mesh_limit_has_true_spatial_derivative
    (hG.differentiable (by simp)) hD (t,x)).comp_hasDerivAt t
      (hopfClockTimeSlice_hasDerivAt x t)
  have he (r : ℝ) : e (D ((t,x),r)) = hopfClockScaledJet F ((t,x),r) := by
    have hs := (actual_spatial_slice_hasFDerivAt (hG.differentiable (by simp) ((t,x),r))).comp_hasDerivAt t
      (hopfClockTimeSlice_hasDerivAt x t)
    exact hs.unique (hopfClockScaledJet_in_time hF t r x)
  have hlim := e.continuous.continuousAt.tendsto.comp (hopfJointMesh_point_limit hD (t,x))
  change Tendsto (fun n : ℕ => e (meshAverage (fun r => D ((t,x),r)) (n+1))) atTop
    (𝓝 (e (jointMeshLimit D (t,x)))) at hlim
  have hp (n : ℕ) : e (meshAverage (fun r => D ((t,x),r)) (n+1)) =
      meshAverage (fun r => hopfClockScaledJet F ((t,x),r)) (n+1) := by
    simp only [meshAverage,map_smul,map_sum,he]
  simp only [hp] at hlim
  let K : Set HopfClockPlane := {(t,x)}
  have hK : IsCompact K := isCompact_singleton
  have hftc := (actual_equal_mesh_uniform_on_compact_parameters
    (F:=fun q : HopfClockPlane × ℝ => q.2 • hopfClockMixedTensor F (q.1.2,q.1.1*q.2))
    (D:=hopfClockScaledJet F) hK (hopfClockScaledJet_continuous hF).continuousOn
    (fun y _ r _ => hopfClockScaledJet_in_mesh hF y.1 r y.2)).tendsto_at
      (show (t,x) ∈ K from mem_singleton (t,x))
  simp only [mul_one,one_smul,mul_zero,zero_smul,sub_zero] at hftc
  have heq := tendsto_nhds_unique hlim hftc
  change HasDerivAt (fun z => hopfSignedClockPrimitive F (z,x)) (e (jointMeshLimit D (t,x))) t at h
  rwa [heq] at h

def hopfClockTimeScale (t : ℝ) : HopfClockPlane →L[ℝ] HopfClockPlane :=
  (t • ContinuousLinearMap.fst ℝ ℝ X3).prod (ContinuousLinearMap.snd ℝ ℝ X3)

theorem hopfClockTimeScale_apply (t : ℝ) (p : HopfClockPlane) :
    hopfClockTimeScale t p = (t*p.1,p.2) := rfl

private def hopfClockBilinearPrecomp (A : HopfClockPlane →L[ℝ] HopfClockPlane) :
    HopfClockBilinear →L[ℝ] HopfClockBilinear :=
  let L := (ContinuousLinearMap.compL ℝ HopfClockPlane HopfClockPlane
    (HopfClockPlane →L[ℝ] ℝ)).flip A
  let S := (ContinuousLinearMap.flipₗᵢ ℝ HopfClockPlane HopfClockPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  (S.comp (L.comp S)).comp L

private theorem hopfClockBilinearPrecomp_apply (A : HopfClockPlane →L[ℝ] HopfClockPlane)
    (H : HopfClockBilinear) (u v : HopfClockPlane) :
    hopfClockBilinearPrecomp A H u v = H (A u) (A v) := rfl

def hopfClockRescaled (F : HopfClockPlane → HopfClockBilinear) (t : ℝ)
    (p : HopfClockPlane) : HopfClockBilinear :=
  hopfClockBilinearPrecomp (hopfClockTimeScale t) (F (hopfClockTimeScale t p))

theorem hopfClockRescaled_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) : ContDiff ℝ ∞ (hopfClockRescaled F t) := by
  let A := hopfClockTimeScale t
  let B := hopfClockBilinearPrecomp A
  have hB := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfClockBilinear)
    (F:=HopfClockBilinear) (n:=∞) B
  change ContDiff ℝ ∞ ((B : HopfClockBilinear → HopfClockBilinear) ∘ F ∘ A)
  exact hB.comp (hF.comp A.contDiff)

theorem hopfClockRescaled_signedClosed {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F) (t : ℝ) :
    HopfClockSignedClosed (hopfClockRescaled F t) := by
  intro p a b c
  let A := hopfClockTimeScale t
  let B := hopfClockBilinearPrecomp A
  have hB := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfClockBilinear)
    (F:=HopfClockBilinear) (x:=F (A p)) B
  have hA := A.hasFDerivAt (x:=p)
  have hD := (hF.differentiable (by simp) (A p)).hasFDerivAt
  have hStep := HasFDerivAt.comp (𝕜:=ℝ) (E:=HopfClockPlane) (F:=HopfClockPlane)
    (G:=HopfClockBilinear) (f:=A) (f':=A) (g:=F) (g':=fderiv ℝ F (A p)) p hD hA
  have hF' := HasFDerivAt.comp (𝕜:=ℝ) (E:=HopfClockPlane) (F:=HopfClockBilinear)
    (G:=HopfClockBilinear) (f:=F ∘ A) (f':=(fderiv ℝ F (A p)).comp A)
    (g:=B) (g':=B) p hB hStep
  change HasFDerivAt (hopfClockRescaled F t) (B.comp ((fderiv ℝ F (A p)).comp A)) p at hF'
  rw [hF'.fderiv]
  simpa only [ContinuousLinearMap.comp_apply,B,hopfClockBilinearPrecomp_apply] using
    hC (A p) (A a) (A b) (A c)

private theorem hopfClockRescaled_mixed_slots (F : HopfClockPlane → HopfClockBilinear)
    (t r : ℝ) (x v : X3) :
    hopfClockRescaled F t (r,x) (1,0) (0,v) = t * F (t*r,x) (1,0) (0,v) := by
  rw [hopfClockRescaled,hopfClockBilinearPrecomp_apply]
  simp only [hopfClockTimeScale_apply,mul_one,mul_zero]
  rw [show ((t,0) : HopfClockPlane) = t • ((1,0) : HopfClockPlane) by simp [Prod.smul_mk],
    map_smul,smul_apply,smul_eq_mul]

theorem hopfSignedClockPrimitive_eq_rescaled_period {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : X3) :
    hopfSignedClockPrimitive F (t,x) = hopfMixedPeriod (hopfClockRescaled F t) x := by
  ext v
  have h := hopfMixedPeriod_apply_tendsto (hopfClockRescaled_contDiff hF t) x v
  simp only [hopfClockRescaled_mixed_slots] at h
  exact tendsto_nhds_unique (hopfSignedClockPrimitive_apply_tendsto hF t x v) h

theorem hopfSignedClockPrimitive_spatial_endpoint {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F) (t : ℝ) (x u v : X3) :
    fderiv ℝ (fun y => hopfSignedClockPrimitive F (t,y)) x u v -
      fderiv ℝ (fun y => hopfSignedClockPrimitive F (t,y)) x v u =
      F (t,x) (0,u) (0,v) - F (0,x) (0,u) (0,v) := by
  have he : (fun y => hopfSignedClockPrimitive F (t,y)) = hopfMixedPeriod (hopfClockRescaled F t) :=
    funext (hopfSignedClockPrimitive_eq_rescaled_period hF t)
  rw [he,hopfMixedPeriod_signed_endpoint (hopfClockRescaled_contDiff hF t)
    (hopfClockRescaled_signedClosed hF hC t)]
  simp only [hopfClockRescaled,hopfClockBilinearPrecomp_apply,hopfClockTimeScale_apply,mul_one,mul_zero]

theorem hopfSignedClockPrimitive_shift {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hP : ∀ p, F (hopfClockShift p) = F p) (t : ℝ) (x : X3) :
    hopfSignedClockPrimitive F (t+1,x) - hopfSignedClockPrimitive F (t,x) =
      hopfMixedPeriod F x := by
  let G (z : ℝ) := hopfSignedClockPrimitive F (z+1,x) - hopfSignedClockPrimitive F (z,x)
  have hg (z : ℝ) : HasDerivAt G 0 z := by
    have hp : hopfClockMixedTensor F (x,z+1) = hopfClockMixedTensor F (x,z) := by
      have h := hP (z,x)
      change F (z+1,x+0) = F (z,x) at h
      simpa only [hopfClockMixedTensor,add_zero] using congrArg hopfClockMixedReadout h
    have h₁ := (hopfSignedClockPrimitive_hasDerivAt hF (z+1) x).scomp z
      ((hasDerivAt_id' z).add_const 1)
    rw [one_smul] at h₁
    change HasDerivAt (fun y => hopfSignedClockPrimitive F (y+1,x))
      (hopfClockMixedTensor F (x,z+1)) z at h₁
    have H := h₁.fun_sub (hopfSignedClockPrimitive_hasDerivAt hF z x)
    simpa only [G,hp,sub_self] using H
  have h := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) t 0
  change G t = G 0 at h
  simpa only [G,zero_add,hopfSignedClockPrimitive_one hF,hopfSignedClockPrimitive_zero hF,sub_zero] using h

theorem hopfActualSignedClockPrimitive_shift (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (t : ℝ) (x : X3) :
    hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t+1,x) -
      hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) =
      hopfMixedPeriod (hopfClockPullback Ω s hs) x :=
  hopfSignedClockPrimitive_shift hF (hopfClockPullback_periodOne Ω s hs) t x

private def hopfClockTranslate (F : HopfClockPlane → HopfClockBilinear) (a : ℝ)
    (p : HopfClockPlane) : HopfClockBilinear := F (p.1+a,p.2)

private theorem hopfClockTranslate_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (a : ℝ) : ContDiff ℝ ∞ (hopfClockTranslate F a) :=
  hF.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

/-- A signed mesh over either ordering of two actual clock times
recovers the difference of the primitive at its ordered endpoints. -/
theorem hopfSignedClockPrimitive_interval_tendsto {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (a b : ℝ) (x v : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun r =>
      (b-a) * F (a+(b-a)*r,x) (1,0) (0,v)) (n+1)) atTop
      (𝓝 (hopfSignedClockPrimitive F (b,x) v - hopfSignedClockPrimitive F (a,x) v)) := by
  let FA := hopfClockTranslate F a
  have hFA := hopfClockTranslate_contDiff hF a
  let G (z : ℝ) := hopfSignedClockPrimitive F (z+a,x) - hopfSignedClockPrimitive FA (z,x)
  have hg (z : ℝ) : HasDerivAt G 0 z := by
    have h₁ := (hopfSignedClockPrimitive_hasDerivAt hF (z+a) x).scomp z
      ((hasDerivAt_id' z).add_const a)
    rw [one_smul] at h₁
    change HasDerivAt (fun y => hopfSignedClockPrimitive F (y+a,x))
      (hopfClockMixedTensor F (x,z+a)) z at h₁
    have hz := h₁.fun_sub (hopfSignedClockPrimitive_hasDerivAt hFA z x)
    simpa only [G,FA,hopfClockTranslate,hopfClockMixedTensor,sub_self] using hz
  have h := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt)
    (fun z => (hg z).deriv) (b-a) 0
  change G (b-a) = G 0 at h
  have he : hopfSignedClockPrimitive FA (b-a,x) =
      hopfSignedClockPrimitive F (b,x) - hopfSignedClockPrimitive F (a,x) := by
    have hzero : hopfSignedClockPrimitive FA (0,x) = 0 := hopfSignedClockPrimitive_zero hFA x
    simp only [G,zero_add,hzero,sub_zero,sub_add_cancel] at h
    exact eq_sub_iff_add_eq.2 ((add_comm _ _).trans (sub_eq_iff_eq_add.1 h).symm)
  have hm := hopfSignedClockPrimitive_apply_tendsto hFA (b-a) x v
  rw [he] at hm
  simpa only [FA,hopfClockTranslate,add_comm _ a,sub_apply] using hm

#print axioms hopfSignedClockPrimitive_interval_tendsto
#print axioms hopfSignedClockIntegrand_contDiff
#print axioms hopfSignedClockPrimitive_contDiff
#print axioms hopfSignedClockPrimitive_apply_tendsto
#print axioms hopfSignedClockPrimitive_zero
#print axioms hopfSignedClockPrimitive_one
#print axioms hopfSignedClockPrimitive_hasDerivAt
#print axioms hopfClockTimeScale_apply
#print axioms hopfClockRescaled_contDiff
#print axioms hopfClockRescaled_signedClosed
#print axioms hopfSignedClockPrimitive_eq_rescaled_period
#print axioms hopfSignedClockPrimitive_spatial_endpoint
#print axioms hopfSignedClockPrimitive_shift
#print axioms hopfActualSignedClockPrimitive_shift
end CannasHarness.Ch17ActualHopf
