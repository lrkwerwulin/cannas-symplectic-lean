import CannasHarness.Chapter18ActualNativeCotangentClockGluing
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Cannas §18.1: identify the actually fitted cotangent covector by the
inverse of the native derivative of its physical base slice, independently
of the selected representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "AT" => ActualNativeBaseClockAtlas E M
local notation "D" => Fiber E

def nativePhysicalClockSlice (A : AT) (t : ℝ) : M → M := fun m => A.physical (t,m)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativePhysicalClockSlice_continuous (A : AT) (t : ℝ) :
    Continuous (nativePhysicalClockSlice A t) :=
  A.physical_continuous.comp (continuous_const.prodMk continuous_id)

private theorem actual_slice_chart_derivative (a : M) {x : M} {f : M → M}
    {k : E → E} {L : E →L[ℝ] E}
    (hx : x ∈ (chartAt E a).source) (hy : f x ∈ (chartAt E a).source)
    (hf : ContinuousAt f x)
    (hk : HasFDerivAt k L (chartAt E a x))
    (hrep : k =ᶠ[𝓝 (chartAt E a x)] fun v : E => chartAt E a (f ((chartAt E a).symm v))) :
    MDifferentiableAt IE IE f x ∧
      mfderiv IE IE f x =
        (mfderiv IE IE (chartAt E a).symm (chartAt E a (f x))).comp
          (L.comp (mfderiv IE IE (chartAt E a) x)) := by
  let e := chartAt E a
  have he : e.MDifferentiable IE IE := mdifferentiable_chart (I := IE) a
  have hV : k (e x) = e (f x) := by
    have h := hrep.self_of_nhds
    change k (e x) = e (f (e.symm (e x))) at h
    rwa [e.left_inv hx] at h
  let g : M → M := e.symm ∘ k ∘ e
  have hgerm : g =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).tendsto.eventually hrep,
      hf.tendsto.eventually (e.open_source.mem_nhds hy)] with m hm hkm hfm
    change k (e m) = e (f (e.symm (e m))) at hkm
    change e.symm (k (e m)) = f m
    rw [hkm, e.left_inv hm, e.left_inv hfm]
  have hKD : HasMFDerivAt IE IE k (e x) L := hk.hasMFDerivAt
  have hD₀ : MDifferentiableAt IE IE (k ∘ e) x :=
    hKD.mdifferentiableAt.comp x (he.mdifferentiableAt hx)
  have hD₁ : MDifferentiableAt IE IE e.symm ((k ∘ e) x) := by
    change MDifferentiableAt IE IE e.symm (k (e x))
    rw [hV]
    exact he.mdifferentiableAt_symm (e.map_source hy)
  have hD : MDifferentiableAt IE IE g x := hD₁.comp x hD₀
  have hEq : mfderiv IE IE g x = mfderiv IE IE f x := hgerm.mfderiv_eq
  refine ⟨hgerm.mdifferentiableAt_iff.mp hD, ?_⟩
  rw [← hEq]
  change mfderiv IE IE (e.symm ∘ (k ∘ e)) x = _
  rw [mfderiv_comp x hD₁ hD₀,
    mfderiv_comp x hKD.mdifferentiableAt (he.mdifferentiableAt hx), hKD.mfderiv]
  change (mfderiv IE IE e.symm (k (e x))).comp (L.comp (mfderiv IE IE e x)) = _
  rw [hV]

/-- The inverse in the literal local formula for the cotangent map is a
two-sided inverse to the actual native spatial derivative of the
physical base slice. The true native output covector precomposes with
this inverse. No cotangent derivative or preserved form is input. -/
theorem nativeClockChart_actual_dual_inverse (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) :
    let f := nativePhysicalClockSlice A u.1
    let L := mfderiv IE IE f u.2.proj
    MDifferentiableAt IE IE f u.2.proj ∧
      ∃ B : E →L[ℝ] E, B.comp L = ContinuousLinearMap.id ℝ E ∧
        L.comp B = ContinuousLinearMap.id ℝ E ∧
        ((nativeClockChartMap A a u).snd : D) = (u.2.snd : D).comp B := by
  dsimp only
  let e := chartAt E a
  let t := u.1
  let x := u.2.proj
  let f := nativePhysicalClockSlice A t
  let y := f x
  let F := A.forward a
  let G := A.backward a
  let C := A.base_clock a
  have hx : x ∈ e.source := hu.1
  have hy : y ∈ e.source := hu.2.2
  have hm : (t,e x) ∈ A.source a := hu.2.1
  have hrep : (fun v : E => F (t,v)) =ᶠ[𝓝 (e x)] fun v => e (f (e.symm v)) :=
    A.represented_slice a t x hx hy hm
  have hFy : F (t,e x) = e y := by
    have h := hrep.self_of_nhds
    change F (t,e x) = e (f (e.symm (e x))) at h
    rwa [e.left_inv hx] at h
  let Xfor : E →L[ℝ] E := mfderiv IE IE e x
  let Xinv : E →L[ℝ] E := mfderiv IE IE e.symm (e x)
  let Yfor : E →L[ℝ] E := mfderiv IE IE e y
  let Yinv : E →L[ℝ] E := mfderiv IE IE e.symm (e y)
  let P := spatial F (t,e x)
  let Q := spatial G (t,e y)
  let L := mfderiv IE IE f x
  let B := Xinv.comp (Q.comp Yfor)
  have hF : HasFDerivAt (fun v : E => F (t,v)) P (e x) :=
    spatial_hasFDerivAt_slice
      (((A.forward_smooth a _ hm).contDiffAt
        (C.open_source.mem_nhds hm)).differentiableAt (by simp))
  obtain ⟨hFD,hL⟩ := actual_slice_chart_derivative a hx hy
    (nativePhysicalClockSlice_continuous A t).continuousAt hF hrep
  change L = Yinv.comp (P.comp Xfor) at hL
  have he : e.MDifferentiable IE IE := mdifferentiable_chart (I := IE) a
  have hXl : Xinv.comp Xfor = ContinuousLinearMap.id ℝ E := he.symm_comp_deriv hx
  have hXr : Xfor.comp Xinv = ContinuousLinearMap.id ℝ E := by
    have h := he.comp_symm_deriv (e.map_source hx)
    have hd : (mfderiv IE IE e (e.symm (e x)) : E →L[ℝ] E) = Xfor :=
      mfderiv_congr_point (e.left_inv hx)
    change (mfderiv IE IE e (e.symm (e x)) : E →L[ℝ] E).comp Xinv =
      ContinuousLinearMap.id ℝ E at h
    rwa [hd] at h
  have hYl : Yinv.comp Yfor = ContinuousLinearMap.id ℝ E := he.symm_comp_deriv hy
  have hYr : Yfor.comp Yinv = ContinuousLinearMap.id ℝ E := by
    have h := he.comp_symm_deriv (e.map_source hy)
    have hd : (mfderiv IE IE e (e.symm (e y)) : E →L[ℝ] E) = Yfor :=
      mfderiv_congr_point (e.left_inv hy)
    change (mfderiv IE IE e (e.symm (e y)) : E →L[ℝ] E).comp Yinv =
      ContinuousLinearMap.id ℝ E at h
    rwa [hd] at h
  have hQl : Q.comp P = ContinuousLinearMap.id ℝ E := by
    have h := actual_inverse_left_spatial C hm
    change (spatial G (t,F (t,e x))).comp P = _ at h
    rwa [hFy] at h
  have hQr : P.comp Q = ContinuousLinearMap.id ℝ E := by
    have h := actual_inverse_right_spatial C hm
    change P.comp (spatial G (t,F (t,e x))) = _ at h
    rwa [hFy] at h
  refine ⟨hFD, B, ?_, ?_, ?_⟩
  · change B.comp L = _
    calc
      B.comp L = Xinv.comp (Q.comp ((Yfor.comp Yinv).comp (P.comp Xfor))) := by
        rw [hL]; rfl
      _ = Xinv.comp ((Q.comp P).comp Xfor) := by rw [hYr, id_comp, comp_assoc]
      _ = _ := by rw [hQl, id_comp, hXl]
  · change L.comp B = _
    calc
      L.comp B = Yinv.comp (P.comp ((Xfor.comp Xinv).comp (Q.comp Yfor))) := by
        rw [hL]; rfl
      _ = Yinv.comp ((P.comp Q).comp Yfor) := by rw [hXr, id_comp, comp_assoc]
      _ = _ := by rw [hQr, id_comp, hYl]
  · let w := cotExtChart a u.2
    let w' := liftedCotangentClock F G w t
    let q := nativeClockChartMap A a u
    have hw : w = (e x,(u.2.snd : D).comp Xinv) :=
      (cotExt_apply a u.2).trans (cotChart_explicit a u.2 hx)
    have hw₁ : w'.1 = e y := by
      change F (t,w.1) = e y
      rw [hw]
      exact hFy
    have hw₂ : w'.2 = ((u.2.snd : D).comp Xinv).comp Q := by
      change w.2.comp (spatial G (t,F (t,w.1))) = _
      rw [hw]
      change ((u.2.snd : D).comp Xinv).comp (spatial G (t,F (t,e x))) = _
      rw [hFy]
    have ht : w' ∈ (cotExtChart (E := E) a).target := by
      rw [cotExt_toPartialEquiv (E := E) a]
      change w' ∈ (cotChart a).target
      rw [cotChart_target]
      refine ⟨?_,mem_univ _⟩
      rw [hw₁]
      exact e.map_source hy
    have hp : q.proj = y := nativeClockChartMap_on_base A a hu
    have hp' : q.proj ∈ e.source := by rw [hp]; exact hy
    have hrepQ : cotExtChart a q = w' := (cotExtChart a).right_inv ht
    have hqc : (cotExtChart a q).2 = (q.snd : D).comp Yinv := by
      rw [cotExt_apply, cotChart_explicit a q hp']
      change (q.snd : D).comp (mfderiv IE IE e.symm (e q.proj)) = _
      rw [hp]
    have hpc : (q.snd : D).comp Yinv = ((u.2.snd : D).comp Xinv).comp Q :=
      hqc.symm.trans ((congrArg Prod.snd hrepQ).trans hw₂)
    change (q.snd : D) = (u.2.snd : D).comp B
    calc
      _ = ((q.snd : D).comp Yinv).comp Yfor := by rw [comp_assoc,hYl,comp_id]
      _ = _ := by rw [hpc]; rfl

/-- This characterization holds for the fitted map on its actual open
domain, even though the proof may choose any one available chart. -/
theorem nativeCotangentFittedClock_actual_dual_inverse (A : AT)
    (u : nativeCotangentCoveredClock A) :
    let f := nativePhysicalClockSlice A u.val.1
    let L := mfderiv IE IE f u.val.2.proj
    MDifferentiableAt IE IE f u.val.2.proj ∧
      ∃ B : E →L[ℝ] E, B.comp L = ContinuousLinearMap.id ℝ E ∧
        L.comp B = ContinuousLinearMap.id ℝ E ∧
        ((nativeCotangentFittedClock A u).snd : D) = (u.val.2.snd : D).comp B := by
  obtain ⟨a,ha⟩ := nativeCotangentCoveredClock_has_chart A u
  dsimp only
  rw [nativeCotangentFittedClock_on_every_chart A a u ha]
  exact nativeClockChart_actual_dual_inverse A a ha

theorem nativeCotangentFittedClock_pullback_covector (A : AT)
    (u : nativeCotangentCoveredClock A) :
    ((nativeCotangentFittedClock A u).snd : D).comp
        (mfderiv IE IE (nativePhysicalClockSlice A u.val.1) u.val.2.proj) =
      (u.val.2.snd : D) := by
  obtain ⟨_,B,hB,_,hp⟩ := nativeCotangentFittedClock_actual_dual_inverse A u
  rw [hp,comp_assoc,hB]
  rfl

#print axioms nativePhysicalClockSlice_continuous
#print axioms nativeClockChart_actual_dual_inverse
#print axioms nativeCotangentFittedClock_actual_dual_inverse
#print axioms nativeCotangentFittedClock_pullback_covector
end CannasHarness.Smooth.Ch18ActualCotangentLift
