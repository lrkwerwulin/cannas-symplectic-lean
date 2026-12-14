import CannasHarness.Chapter17ActualHopfNativeClockPullback
import CannasHarness.Chapter11ActualSmoothMeshParametricLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Signed time-period formula for a real stereographic sheet of the actual
Hopf product. The integrals here are the already validated left-mesh limits
on [0,1]; differentiation and the signed endpoint identity use the exact
finite-mesh results. No stock singular or integration comparison is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 75000

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo (X3)
open Smooth.Ch11ActualRadialMesh
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

abbrev HopfSpatialCovector := X3 →L[ℝ] ℝ

def hopfClockVertical : X3 →L[ℝ] HopfClockPlane := ContinuousLinearMap.inr ℝ ℝ X3

def hopfClockTime : HopfClockPlane := (1,0)

/-- The bounded linear operation of taking (clock, sphere) slots. -/
def hopfClockMixedReadout : HopfClockBilinear →L[ℝ] HopfSpatialCovector :=
  ((ContinuousLinearMap.compL ℝ X3 HopfClockPlane ℝ).flip hopfClockVertical).comp
    (ContinuousLinearMap.apply ℝ (HopfClockPlane →L[ℝ] ℝ) hopfClockTime)

def hopfClockMixedTensor (F : HopfClockPlane → HopfClockBilinear)
    (q : X3 × ℝ) : HopfSpatialCovector :=
  hopfClockMixedReadout (F (q.2,q.1))

theorem hopfClockMixedTensor_apply (F : HopfClockPlane → HopfClockBilinear)
    (x u : X3) (t : ℝ) :
    hopfClockMixedTensor F (x,t) u = F (t,x) (1,0) (0,u) := rfl

theorem hopfClockMixedTensor_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hopfClockMixedTensor F) := by
  have hswap : ContDiff ℝ ∞ (fun q : X3 × ℝ => (q.2,q.1)) :=
    contDiff_snd.prodMk contDiff_fst
  exact hopfClockMixedReadout.contDiff.comp (hF.comp hswap)

def hopfMixedPeriod (F : HopfClockPlane → HopfClockBilinear) : X3 → HopfSpatialCovector :=
  jointMeshLimit (hopfClockMixedTensor F)

theorem hopfMixedPeriod_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hopfMixedPeriod F) :=
  actual_joint_mesh_limit_smooth (hopfClockMixedTensor_contDiff hF)

private theorem hopfJointDeriv_continuous {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) :
    Continuous (jointMeshSpatialDerivative (hopfClockMixedTensor F)) :=
  (show ContDiff ℝ 0 (jointMeshSpatialDerivative (hopfClockMixedTensor F)) from
    actual_jointMeshSpatialDerivative_contDiff (hopfClockMixedTensor_contDiff hF) (by simp)).continuous

theorem hopfMixedPeriod_hasFDerivAt {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (x : X3) :
    HasFDerivAt (hopfMixedPeriod F)
      (jointMeshLimit (jointMeshSpatialDerivative (hopfClockMixedTensor F)) x) x :=
  actual_joint_mesh_limit_has_true_spatial_derivative
    ((hopfClockMixedTensor_contDiff hF).differentiable (by simp))
    (hopfJointDeriv_continuous hF) x

private theorem hopfClockSpatialSlice_hasFDerivAt (x : X3) (t : ℝ) :
    HasFDerivAt (fun y : X3 => (t,y)) hopfClockVertical x := by
  simpa only [hopfClockVertical,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
    ((ContinuousLinearMap.inr ℝ ℝ X3).hasFDerivAt (x:=x)).add_const (t,0)

theorem hopfClockMixedSpatialDerivative_slots {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (x u v : X3) (t : ℝ) :
    jointMeshSpatialDerivative (hopfClockMixedTensor F) (x,t) u v =
      fderiv ℝ F (t,x) (0,u) (1,0) (0,v) := by
  have hh : HasFDerivAt (fun y : X3 => F (t,y))
      ((fderiv ℝ F (t,x)).comp hopfClockVertical) x :=
    (hF.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hopfClockSpatialSlice_hasFDerivAt x t)
  have hT : HasFDerivAt (fun y => hopfClockMixedTensor F (y,t))
      (jointMeshSpatialDerivative (hopfClockMixedTensor F) (x,t)) x :=
    actual_spatial_slice_hasFDerivAt ((hopfClockMixedTensor_contDiff hF).differentiable (by simp) (x,t))
  have hv : HasFDerivAt (fun _ : X3 => v) (0 : X3 →L[ℝ] X3) x :=
    hasFDerivAt_const v x
  have ht : HasFDerivAt (fun _ : X3 => ((1,0) : HopfClockPlane))
      (0 : X3 →L[ℝ] HopfClockPlane) x := hasFDerivAt_const (1,0) x
  have hw : HasFDerivAt (fun _ : X3 => ((0,v) : HopfClockPlane))
      (0 : X3 →L[ℝ] HopfClockPlane) x := hasFDerivAt_const (0,v) x
  have hA := hT.clm_apply hv
  have hB := (hh.clm_apply ht).clm_apply hw
  have he := hA.unique hB
  have hslots := congrArg (fun D : X3 →L[ℝ] ℝ => D u) he
  simpa only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply,hopfClockVertical,ContinuousLinearMap.inr_apply] using hslots

/-- Literal exterior derivative formula on constant coordinate vectors,
evaluated on the genuine sheet. No output closedness is an input. -/
def HopfClockSignedClosed (F : HopfClockPlane → HopfClockBilinear) : Prop :=
  ∀ p a b c : HopfClockPlane,
    fderiv ℝ F p a b c - fderiv ℝ F p b a c + fderiv ℝ F p c a b = 0

def hopfClockPureTimeDerivative (F : HopfClockPlane → HopfClockBilinear)
    (u v : X3) (p : X3 × ℝ) : ℝ :=
  fderiv ℝ F (p.2,p.1) (1,0) (0,u) (0,v)

theorem hopfClock_signed_mixed_equation {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F) (x u v : X3) (t : ℝ) :
    hopfClockPureTimeDerivative F u v (x,t) =
      jointMeshSpatialDerivative (hopfClockMixedTensor F) (x,t) u v -
        jointMeshSpatialDerivative (hopfClockMixedTensor F) (x,t) v u := by
  rw [hopfClockMixedSpatialDerivative_slots hF,hopfClockMixedSpatialDerivative_slots hF]
  have he := hC (t,x) (1,0) (0,u) (0,v)
  unfold hopfClockPureTimeDerivative
  linarith only [he]

private def hopfClockVerticalPair (u v : X3) : HopfClockBilinear →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (hopfClockVertical v)).comp
    (ContinuousLinearMap.apply ℝ (HopfClockPlane →L[ℝ] ℝ) (hopfClockVertical u))

private theorem hopfClockTimeSlice_hasDerivAt (x : X3) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (z,x)) hopfClockTime t := by
  simpa only [hopfClockTime,ContinuousLinearMap.inl_apply,Prod.mk_add_mk,zero_add,add_zero] using
    ((ContinuousLinearMap.inl ℝ ℝ X3).hasFDerivAt (x:=t)).hasDerivAt.add_const ((0:ℝ),x)

private theorem hopfClockPureTimeDerivative_hasDerivAt
    {F : HopfClockPlane → HopfClockBilinear} (hF : ContDiff ℝ ∞ F) (x u v : X3) (t : ℝ) :
    HasDerivAt (fun z : ℝ => F (z,x) (0,u) (0,v))
      (hopfClockPureTimeDerivative F u v (x,t)) t := by
  have h := ((hF.differentiable (by simp) (t,x)).hasFDerivAt).comp_hasDerivAt t
    (hopfClockTimeSlice_hasDerivAt x t)
  exact (hopfClockVerticalPair u v).hasFDerivAt.comp_hasDerivAt t h

private theorem hopfClockPureTimeDerivative_continuous
    {F : HopfClockPlane → HopfClockBilinear} (hF : ContDiff ℝ ∞ F) (u v : X3) :
    Continuous (hopfClockPureTimeDerivative F u v) := by
  have hD : Continuous (fun q : X3 × ℝ => fderiv ℝ F (q.2,q.1) hopfClockTime) :=
    (hF.continuous_fderiv_apply (by simp)).comp
      ((continuous_snd.prodMk continuous_fst).prodMk continuous_const)
  exact (hopfClockVerticalPair u v).continuous.comp hD

private theorem hopf_map_meshAverage
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) (f : ℝ → E) (N : ℕ) :
    L (meshAverage f N) = meshAverage (L ∘ f) N := by
  simp [meshAverage]

private def hopfSpatialSignedEval (u v : X3) :
    (X3 →L[ℝ] HopfSpatialCovector) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ HopfSpatialCovector u)) -
  ((ContinuousLinearMap.apply ℝ ℝ u).comp
    (ContinuousLinearMap.apply ℝ HopfSpatialCovector v))

/-- Signed endpoint formula for the actual mixed clock period. For a
periodic pullback the right-hand side vanishes; there is no boundary term
discarded by convention. -/
theorem hopfMixedPeriod_signed_endpoint {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hC : HopfClockSignedClosed F) (x u v : X3) :
    fderiv ℝ (hopfMixedPeriod F) x u v - fderiv ℝ (hopfMixedPeriod F) x v u =
      F (1,x) (0,u) (0,v) - F (0,x) (0,u) (0,v) := by
  let D := jointMeshSpatialDerivative (hopfClockMixedTensor F)
  let L := hopfSpatialSignedEval u v
  have hK : IsCompact ({x} : Set X3) := isCompact_singleton
  have hX : x ∈ ({x} : Set X3) := mem_singleton x
  have h1 := (actual_joint_mesh_limit_uniform_on_compact hK
    (hopfJointDeriv_continuous hF).continuousOn).tendsto_at hX
  have h2 : Tendsto (fun n : ℕ => L (meshAverage (fun t => D (x,t)) (n+1)))
      atTop (𝓝 (L (jointMeshLimit D x))) := L.continuous.continuousAt.tendsto.comp h1
  have hm : (fun n : ℕ => L (meshAverage (fun t => D (x,t)) (n+1))) =
      (fun n : ℕ => meshAverage (fun t => hopfClockPureTimeDerivative F u v (x,t)) (n+1)) := by
    funext n
    calc
      L (meshAverage (fun t => D (x,t)) (n+1)) =
          meshAverage (fun t => L (D (x,t))) (n+1) :=
        hopf_map_meshAverage L (fun t => D (x,t)) (n+1)
      _ = meshAverage (fun t => hopfClockPureTimeDerivative F u v (x,t)) (n+1) := by
        apply congrArg (fun f : ℝ → ℝ => meshAverage f (n+1))
        funext t
        exact (hopfClock_signed_mixed_equation hF hC x u v t).symm
  rw [hm] at h2
  have h3 := (actual_equal_mesh_uniform_on_compact_parameters
    (F := fun p : X3 × ℝ => F (p.2,p.1) (0,u) (0,v))
    (D := hopfClockPureTimeDerivative F u v) hK
    (hopfClockPureTimeDerivative_continuous hF u v).continuousOn
    (fun y _ t _ => hopfClockPureTimeDerivative_hasDerivAt hF y u v t)).tendsto_at hX
  rw [(hopfMixedPeriod_hasFDerivAt hF x).fderiv]
  exact tendsto_nhds_unique h2 h3

theorem hopfActualMixedPeriod_closed_in_each_stereo (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1)
    (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) (x u v : X3) :
    fderiv ℝ (hopfMixedPeriod (hopfClockPullback Ω s hs)) x u v -
      fderiv ℝ (hopfMixedPeriod (hopfClockPullback Ω s hs)) x v u = 0 := by
  have hP : hopfClockPullback Ω s hs (1,x) = hopfClockPullback Ω s hs (0,x) := by
    simpa only [hopfClockShift,Prod.mk_add_mk,zero_add,add_zero] using
      hopfClockPullback_periodOne Ω s hs ((0:ℝ),x)
  rw [hopfMixedPeriod_signed_endpoint hF hC,hP,sub_self]

/-- The actual scalar readout of this covector is the unique limit of
signed mixed-slot means on the real t in [0,1] representing the circle. -/
theorem hopfMixedPeriod_apply_tendsto {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (x u : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun t => F (t,x) (1,0) (0,u)) (n+1))
      atTop (𝓝 (hopfMixedPeriod F x u)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ u
  have hx : x ∈ ({x} : Set X3) := mem_singleton x
  have h1 := (actual_joint_mesh_limit_uniform_on_compact
    (isCompact_singleton : IsCompact ({x} : Set X3))
    (hopfClockMixedTensor_contDiff hF).continuous.continuousOn).tendsto_at hx
  have h2 : Tendsto
      (fun n : ℕ => L (meshAverage (fun t => hopfClockMixedTensor F (x,t)) (n+1)))
      atTop (𝓝 (hopfMixedPeriod F x u)) :=
    L.continuous.continuousAt.tendsto.comp h1
  have he : (fun n : ℕ => L (meshAverage (fun t => hopfClockMixedTensor F (x,t)) (n+1))) =
      (fun n : ℕ => meshAverage (fun t => F (t,x) (1,0) (0,u)) (n+1)) := by
    funext n
    exact hopf_map_meshAverage L (fun t => hopfClockMixedTensor F (x,t)) (n+1)
  rwa [he] at h2

theorem hopfActualMixedPeriod_tendsto_native_clock_mesh
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (x u : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun t =>
      Ω (hopfClockSheet s hs (t,x))
        (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) (t,x) (1,0))
        (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) (t,x) (0,u))) (n+1))
      atTop (𝓝 (hopfMixedPeriod (hopfClockPullback Ω s hs) x u)) :=
  hopfMixedPeriod_apply_tendsto hF x u

#print axioms hopfMixedPeriod_apply_tendsto
#print axioms hopfActualMixedPeriod_tendsto_native_clock_mesh


#print axioms hopfClockMixedTensor_apply
#print axioms hopfClockMixedTensor_contDiff
#print axioms hopfMixedPeriod_contDiff
#print axioms hopfMixedPeriod_hasFDerivAt
#print axioms hopfClockMixedSpatialDerivative_slots
#print axioms hopfClock_signed_mixed_equation
#print axioms hopfMixedPeriod_signed_endpoint
#print axioms hopfActualMixedPeriod_closed_in_each_stereo
end CannasHarness.Ch17ActualHopf

