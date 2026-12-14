import CannasHarness.Chapter18ActualNativeBaseClockGenerator
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas §18.1: the literal scalar H(z)=z(X(proj z)) on the actual
native cotangent bundle. Its chart representatives are the existing
original local Hamiltonian, with the original signed derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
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
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- Evaluation of the same physical zero-time vector by the actual
native covector over the same point, defined on all of stock T*M. -/
def nativeCotangentClockHamiltonian (A : AT) (z : CR) : ℝ :=
  z.snd (nativeBaseClockGenerator A z.proj)

private theorem nativeHamiltonian_chart_coordinates_at (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart a z =
      (chartAt E a z.proj,
        z.snd.comp (mfderiv IE IE (chartAt E a).symm (chartAt E a z.proj))) :=
  (cotExt_apply a z).trans (cotChart_explicit a z hz)

/-- Exact equality with the existing physical local Hamiltonian in
each genuinely admitted native cotangent chart, not just at zero
covectors or modulo a constant. -/
theorem nativeCotangentClockHamiltonian_in_chart (A : AT) (Z : ActualNativeClockZero A)
    (a : M) (z : CR) (hz : z.proj ∈ (chartAt E a).source) :
    nativeCotangentClockHamiltonian A z =
      bookLiftHamiltonian (A.generator a) (cotExtChart a z) := by
  let e := chartAt E a
  let X := nativeBaseClockGenerator A z.proj
  let d := mfderiv IE IE e z.proj
  let b := mfderiv IE IE e.symm (e z.proj)
  have he : e.MDifferentiable IE IE := mdifferentiable_chart (I := IE) a
  have hbd : b.comp d = ContinuousLinearMap.id ℝ E := he.symm_comp_deriv hz
  have hXX : d X = A.generator a (e z.proj) := nativeBaseClockGenerator_chart A Z a hz
  rw [nativeHamiltonian_chart_coordinates_at a z hz]
  change z.snd X = z.snd (b (A.generator a (e z.proj)))
  rw [← hXX]
  have h := congrArg (fun L : E →L[ℝ] E => L X) hbd
  exact congrArg z.snd h.symm

theorem nativeCotangentClockHamiltonian_chart_germ (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    nativeCotangentClockHamiltonian A =ᶠ[𝓝 z]
      bookLiftHamiltonian (A.generator a) ∘ cotExtChart a := by
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
  exact nativeCotangentClockHamiltonian_in_chart A Z a u hu

theorem nativeCotangentClockHamiltonian_chart_contDiffAt
    (A : AT) (Z : ActualNativeClockZero A) (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    ContDiffAt ℝ ∞ (bookLiftHamiltonian (A.generator a)) (cotExtChart a z) := by
  let w := cotExtChart a z
  have hx : w.1 = chartAt E a z.proj := congrArg Prod.fst (nativeHamiltonian_chart_coordinates_at a z hz)
  have hm : ((0 : ℝ),w.1) ∈ A.source a := by
    rw [hx]
    exact Z.chart_mark a z.proj hz
  have hX := actualBaseClockGenerator_contDiffAt_chart_mark A a hm
  have h : ContDiffAt ℝ ∞ (fun q : Phase E => A.generator a q.1) w := hX.comp w contDiffAt_fst
  exact contDiffAt_snd.clm_apply h

private theorem nativeHamiltonian_cotangentChart_smooth_at (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    ContMDiffAt IC IP ∞ (cotExtChart a) z := by
  have hs : z ∈ (cotChart (E := E) a).source := by
    rw [cotChart_source]
    exact hz
  exact contMDiffAt_extChartAt' (I := IC) (x := zeroCot (E := E) a) hs

theorem nativeCotangentClockHamiltonian_smooth (A : AT) (Z : ActualNativeClockZero A) :
    ContMDiff IC IR ∞ (nativeCotangentClockHamiltonian A) := by
  intro z
  let a := z.proj
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have h := (nativeCotangentClockHamiltonian_chart_contDiffAt A Z a hz).contMDiffAt.comp z
    (nativeHamiltonian_cotangentChart_smooth_at a hz)
  exact h.congr_of_eventuallyEq (nativeCotangentClockHamiltonian_chart_germ A Z a hz)

theorem nativeCotangentClockHamiltonian_in_chart_tautological
    (A : AT) (Z : ActualNativeClockZero A) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    nativeCotangentClockHamiltonian A z =
      bookTautological (cotExtChart a z) (bookLiftVector (A.generator a) (cotExtChart a z)) :=
  (nativeCotangentClockHamiltonian_in_chart A Z a z hz).trans
    (bookLiftHamiltonian_eq_tautological (A.generator a) (cotExtChart a z))

/-- The derivative on the left is that of the actual smooth global
scalar on the native cotangent manifold. Its evaluation on an
actual tangent vector is the original signed contraction in the
genuine cotangent chart, not the derivative of a substitute scalar. -/
theorem nativeCotangentClockHamiltonian_mfderiv_signed_chart
    (A : AT) (Z : ActualNativeClockZero A) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (v : TangentSpace IC z) :
    mfderiv IC IR (nativeCotangentClockHamiltonian A) z v =
      bookCanonical (bookLiftVector (A.generator a) (cotExtChart a z))
        (mfderiv IC IP (cotExtChart a) z v) := by
  let H := bookLiftHamiltonian (A.generator a)
  let e := cotExtChart (E := E) a
  let w := e z
  have hG : (mfderiv IC IR (nativeCotangentClockHamiltonian A) z : Phase E →L[ℝ] ℝ) =
      mfderiv IC IR (H ∘ e) z :=
    (nativeCotangentClockHamiltonian_chart_germ A Z a hz).mfderiv_eq
  have hH : MDifferentiableAt IP IR H w :=
    ((nativeCotangentClockHamiltonian_chart_contDiffAt A Z a hz).differentiableAt (by simp)).mdifferentiableAt
  have hE : MDifferentiableAt IC IP e z :=
    (nativeHamiltonian_cotangentChart_smooth_at a hz).mdifferentiableAt (by simp)
  have hx : w.1 = chartAt E a z.proj := congrArg Prod.fst (nativeHamiltonian_chart_coordinates_at a z hz)
  have hm : ((0 : ℝ),w.1) ∈ A.source a := by
    rw [hx]
    exact Z.chart_mark a z.proj hz
  have hX := (actualBaseClockGenerator_contDiffAt_chart_mark A a hm).differentiableAt (by simp)
  calc
    _ = mfderiv IC IR (H ∘ e) z v := congrArg (fun L : Phase E →L[ℝ] ℝ => L v) hG
    _ = mfderiv IP IR H w (mfderiv IC IP e z v) :=
      congrArg (fun L : Phase E →L[ℝ] ℝ => L v) (mfderiv_comp z hH hE)
    _ = _ := by
      rw [mfderiv_eq_fderiv]
      exact (bookLiftVector_actual_hamiltonian hX (mfderiv IC IP e z v)).symm

#print axioms nativeCotangentClockHamiltonian_in_chart
#print axioms nativeCotangentClockHamiltonian_chart_germ
#print axioms nativeCotangentClockHamiltonian_chart_contDiffAt
#print axioms nativeCotangentClockHamiltonian_smooth
#print axioms nativeCotangentClockHamiltonian_in_chart_tautological
#print axioms nativeCotangentClockHamiltonian_mfderiv_signed_chart
end CannasHarness.Smooth.Ch18ActualCotangentLift
