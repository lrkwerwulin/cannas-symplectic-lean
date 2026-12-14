import CannasHarness.Chapter18ActualNativeCotangentZeroTimeGerm
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Cannas §18.1: the intrinsic zero-time lifted vector is the actual
native tangent section, is smooth, and has the genuine original
coordinate lift, not an independently chosen chartwise vector field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "IT" => ModelWithCorners.prod IC 𝓘(ℝ,Phase E)
local notation "AT" => ActualNativeBaseClockAtlas E M

private theorem nativeLift_first_chart_coordinate (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    (cotExtChart a z).1 = chartAt E a z.proj :=
  congrArg Prod.fst ((cotExt_apply a z).trans (cotChart_explicit a z hz))

private theorem nativeLift_cotChart_smooth (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    ContMDiffAt IC IP ∞ (cotExtChart a) z := by
  have hs : z ∈ (cotChart (E := E) a).source := by rw [cotChart_source]; exact hz
  exact contMDiffAt_extChartAt' (I := IC) (x := zeroCot (E := E) a) hs

private theorem nativeLift_time_path_coordinate_germ (A : AT) (Z : ActualNativeClockZero A)
    (a : M) (z : CR) (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart a ∘ nativeCotangentClockChartTimePath A a z =ᶠ[𝓝 (0 : ℝ)]
      liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a z) := by
  let w := cotExtChart a z
  let e := chartAt E a
  have hw : w.1 = e z.proj := nativeLift_first_chart_coordinate a z hz
  filter_upwards [nativeCotangentClockChart_source_near_zero A Z a hz] with t ht
  let q := liftedCotangentClock (A.forward a) (A.backward a) w t
  have hvalue := (A.represented_slice a t z.proj ht.1 ht.2.2 ht.2.1).self_of_nhds
  change A.forward a (t,e z.proj) =
    e (A.physical (t,e.symm (e z.proj))) at hvalue
  rw [e.left_inv hz] at hvalue
  have hq₁ : q.1 = e (A.physical (t,z.proj)) := by
    change A.forward a (t,w.1) = _
    rw [hw,hvalue]
  have hq : q ∈ (cotExtChart (E := E) a).target := by
    rw [cotExt_toPartialEquiv (E := E) a]
    change q ∈ (cotChart a).target
    rw [cotChart_target]
    refine ⟨?_,mem_univ _⟩
    rw [hq₁]
    exact e.map_source ht.2.2
  change cotExtChart a ((cotExtChart a).symm q) = q
  exact (cotExtChart a).right_inv hq

/-- Differentiate the actual time-zero germ and then use the actual
native tangent-chart derivative. Both give the original signed
coordinate vector of the local lift. -/
theorem nativeCotangentClockLiftVector_in_chart (A : AT) (Z : ActualNativeClockZero A)
    (a : M) (z : CR) (hz : z.proj ∈ (chartAt E a).source) :
    mfderiv IC IP (cotExtChart a) z (nativeCotangentClockLiftVector A z) =
      bookLiftVector (A.generator a) (cotExtChart a z) := by
  let e := cotExtChart (E := E) a
  let w := e z
  let p := nativeCotangentClockChartTimePath A a z
  let C := A.base_clock a
  have hP := nativeCotangentFittedTimeZeroGerm_velocity A Z z
    (nativeCotangentClockChartTimePath_fitted_germ A Z a hz)
  have hp : MDifferentiableAt IR IC p 0 := hP.2.1.mdifferentiableAt (by simp)
  have hp₀ : p 0 = z := hP.1
  have he : MDifferentiableAt IC IP e (p 0) := by
    rw [hp₀]
    exact (nativeLift_cotChart_smooth a hz).mdifferentiableAt (by simp)
  have hE : (mfderiv IC IP e (p 0) : Phase E →L[ℝ] Phase E) = mfderiv IC IP e z :=
    mfderiv_congr_point hp₀
  have hComp : (mfderiv IR IP (e ∘ p) 0 : ℝ →L[ℝ] Phase E) =
      (mfderiv IC IP e z).comp (mfderiv IR IC p 0) :=
    (mfderiv_comp (0 : ℝ) he hp).trans
      (congrArg (fun D : Phase E →L[ℝ] Phase E => D.comp (mfderiv IR IC p 0)) hE)
  have hw : w.1 = chartAt E a z.proj := nativeLift_first_chart_coordinate a z hz
  have hW : ((0 : ℝ),w.1) ∈ A.source a := by rw [hw]; exact Z.chart_mark a z.proj hz
  obtain ⟨_,_,hv⟩ := actual_local_lift_generator C.open_source C.open_target
    C.smooth_forward C.smooth_backward C.maps_forward C.left_identity C.initial C.velocity_at_zero
    w.1 w.2 hW
  have hwp : (w.1,w.2) = w := rfl
  rw [hwp] at hv
  have hQ : HasDerivAt (e ∘ p) (bookLiftVector (A.generator a) w) 0 :=
    hv.congr_of_eventuallyEq (nativeLift_time_path_coordinate_germ A Z a z hz)
  have hD : (mfderiv IR IP (e ∘ p) 0 : ℝ →L[ℝ] Phase E) = fderiv ℝ (e ∘ p) 0 :=
    mfderiv_eq_fderiv
  have hQ' : mfderiv IR IP (e ∘ p) 0 (1 : ℝ) = bookLiftVector (A.generator a) w :=
    (congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hD).trans hQ.deriv
  calc
    _ = mfderiv IC IP e z (mfderiv IR IC p 0 (1 : ℝ)) :=
      congrArg (fun v : Phase E => mfderiv IC IP e z v) hP.2.2.symm
    _ = _ := (congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hComp).symm.trans hQ'

private theorem nativeLift_actual_chart_vector_smooth (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    ContDiffAt ℝ ∞ (bookLiftVector (A.generator a)) (cotExtChart a z) := by
  let w := cotExtChart a z
  have hw : w.1 = chartAt E a z.proj := nativeLift_first_chart_coordinate a z hz
  have hW : ((0 : ℝ),w.1) ∈ A.source a := by rw [hw]; exact Z.chart_mark a z.proj hz
  have hX := actualBaseClockGenerator_contDiffAt_chart_mark A a hW
  have hDX := hX.fderiv_right (m := ∞) (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fun q : Phase E => A.generator a q.1) w :=
    hX.comp w contDiffAt_fst
  have h₂ : ContDiffAt ℝ ∞ (fun q : Phase E => -q.2.comp (fderiv ℝ (A.generator a) q.1)) w :=
    (contDiffAt_snd.clm_comp (hDX.comp w contDiffAt_fst)).neg
  exact h₁.prodMk h₂

private theorem actualCotExtChart_at_center_proj (z : CR) :
    extChartAt IC z = cotExtChart z.proj := by
  change extChartAt IC z = extChartAt IC (zeroCot (E := E) z.proj)
  exact (FiberBundle.extChartAt (IB := IE) z).trans
    (FiberBundle.extChartAt (IB := IE) (zeroCot (E := E) z.proj)).symm

/-- Smoothness on the actual native tangent bundle over the actual
stock cotangent manifold, not merely smooth chart coefficient data. -/
theorem nativeCotangentClockLiftVectorSection_smooth (A : AT) (Z : ActualNativeClockZero A) :
    ContMDiff IC IT ∞ (nativeCotangentClockLiftVectorSection A) := by
  intro z
  change ContMDiffAt IC IT ∞ (fun u => TotalSpace.mk' (Phase E) u
    (nativeCotangentClockLiftVector A u)) z
  rw [Bundle.contMDiffAt_section z]
  let a := z.proj
  let T := trivializationAt (Phase E) (TangentSpace IC) z
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have hE : extChartAt IC z = cotExtChart a := actualCotExtChart_at_center_proj z
  have hCont : ContMDiffAt IC IP ∞ (bookLiftVector (A.generator a) ∘ cotExtChart a) z :=
    (nativeLift_actual_chart_vector_smooth A Z a hz).contMDiffAt.comp z (nativeLift_cotChart_smooth a hz)
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have he : (fun u : CR => (T (nativeCotangentClockLiftVectorSection A u)).2) =ᶠ[𝓝 z]
      bookLiftVector (A.generator a) ∘ cotExtChart a := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
    have huC : u ∈ (cotChart (E := E) a).source := by rw [cotChart_source]; exact hu
    have huE : u ∈ (extChartAt IC z).source := by
      rw [hE,cotExt_toPartialEquiv]
      exact huC
    have huChart : u ∈ (chartAt (ModelProd E (Fiber E)) z).source := by
      rwa [extChartAt_source] at huE
    have huT : u ∈ T.baseSet := (TangentBundle.trivializationAt_baseSet (I := IC) z).symm ▸ huChart
    have hT : T.continuousLinearMapAt ℝ u = mfderiv IC IP (cotExtChart a) u := by
      rw [← hE]
      exact TangentBundle.continuousLinearMapAt_trivializationAt (I := IC) huChart
    change (T (TotalSpace.mk' (Phase E) u (nativeCotangentClockLiftVector A u))).2 =
      bookLiftVector (A.generator a) (cotExtChart a u)
    rw [← T.continuousLinearMapAt_apply_of_mem ℝ huT,hT]
    exact nativeCotangentClockLiftVector_in_chart A Z a u hu
  exact hCont.congr_of_eventuallyEq he

/-- In the genuine chart, evaluate the original canonical expression
on the actual intrinsic lifted vector and any actual tangent vector.
The result is the actual intrinsic derivative of H. No global
exterior-derivative identification is needed for this chart identity. -/
theorem nativeCotangentClockLiftVector_signed_chart_pairing
    (A : AT) (Z : ActualNativeClockZero A) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    bookCanonical
        (mfderiv IC IP (cotExtChart a) z (nativeCotangentClockLiftVector A z))
        (mfderiv IC IP (cotExtChart a) z v) =
      mfderiv IC IR (nativeCotangentClockHamiltonian A) z v := by
  rw [nativeCotangentClockLiftVector_in_chart A Z a z hz]
  exact (nativeCotangentClockHamiltonian_mfderiv_signed_chart A Z a z hz v).symm

#print axioms nativeCotangentClockLiftVector_in_chart
#print axioms nativeCotangentClockLiftVectorSection_smooth
#print axioms nativeCotangentClockLiftVector_signed_chart_pairing
end CannasHarness.Smooth.Ch18ActualCotangentLift
