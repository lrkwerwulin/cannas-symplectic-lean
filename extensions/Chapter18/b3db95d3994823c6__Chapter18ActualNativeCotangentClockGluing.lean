import CannasHarness.Chapter18ActualCotangentJointClockSmooth
import CannasHarness.Chapter18ActualNativeCotangentClockRepresentatives
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas §18.1: assemble the genuine cotangent clocks on the literal
open union of their common-chart time patches. There is no global
cotangent map in the input. The input only describes the base clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap

/-- Given physical clock and its actual base chart representatives.
Their genuine inverse and local-law data are at base level only. -/
structure ActualNativeBaseClockAtlas (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  physical : ℝ × M → M
  physical_continuous : Continuous physical
  source : M → Set (ℝ × E)
  inverse_source : M → Set (ℝ × E)
  forward : M → ℝ × E → E
  backward : M → ℝ × E → E
  generator : M → E → E
  base_clock : ∀ a : M, ActualLocalBaseClock (forward a) (backward a) (generator a)
    (source a) (inverse_source a)
  forward_smooth : ∀ a : M, ContDiffOn ℝ ∞ (forward a) (source a)
  backward_smooth : ∀ a : M, ContDiffOn ℝ ∞ (backward a) (inverse_source a)
  represented_slice : ∀ (a : M) (t : ℝ) (m : M),
    m ∈ (chartAt E a).source → physical (t,m) ∈ (chartAt E a).source →
    (t,chartAt E a m) ∈ source a →
    (fun y : E => forward a (t,y)) =ᶠ[𝓝 (chartAt E a m)]
      fun y => chartAt E a (physical (t,(chartAt E a).symm y))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IC
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- Initial and moved base points must both lie in the same existing
chart, and the time/base mark must be admitted by that base clock. -/
def nativeClockChartDomain (A : AT) (a : M) : Set (ℝ × CR) :=
  {u | u.2.proj ∈ (chartAt E a).source ∧
    (u.1,chartAt E a u.2.proj) ∈ A.source a ∧
    A.physical (u.1,u.2.proj) ∈ (chartAt E a).source}

theorem nativeClockChartDomain_open (A : AT) (a : M) :
    IsOpen (nativeClockChartDomain A a) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro u hu
  rcases hu with ⟨hi,hm,he⟩
  let e := chartAt E a
  have hp : Continuous (fun w : ℝ × CR => w.2.proj) :=
    (FiberBundle.continuous_proj (Fiber E) (fun x : M => CotFiber (E := E) x)).comp continuous_snd
  have ht : Continuous (fun w : ℝ × CR => (w.1,w.2.proj)) :=
    continuous_fst.prodMk hp
  have hc₀ : ContinuousAt (fun w : ℝ × CR => e w.2.proj) u := by
    have hE : Tendsto (e : M → E) (𝓝 u.2.proj) (𝓝 (e u.2.proj)) :=
      (e.continuousAt (show u.2.proj ∈ e.source from hi)).tendsto
    have hP : Tendsto (fun w : ℝ × CR => w.2.proj) (𝓝 u) (𝓝 u.2.proj) :=
      (hp.continuousAt (x := u)).tendsto
    exact hE.comp hP
  have hc : ContinuousAt (fun w : ℝ × CR => (w.1,e w.2.proj)) u :=
    continuousAt_fst.prodMk hc₀
  filter_upwards [hp.continuousAt.tendsto.eventually (e.open_source.mem_nhds hi),
    hc.tendsto.eventually ((A.base_clock a).open_source.mem_nhds hm),
    (A.physical_continuous.comp ht).continuousAt.tendsto.eventually (e.open_source.mem_nhds he)]
      with w hw₀ hw₁ hw₂
  exact ⟨hw₀,hw₁,hw₂⟩

private theorem actual_cotangent_clock_chart_base (a : M) (z : CR)
    (h : z.proj ∈ (chartAt E a).source) : (cotExtChart a z).1 = chartAt E a z.proj :=
  congrArg Prod.fst ((cotExt_apply a z).trans (cotChart_explicit a z h))

private theorem nativeClockChartDomain_mark (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) : (u.1,(cotExtChart a u.2).1) ∈ A.source a := by
  rw [actual_cotangent_clock_chart_base a u.2 hu.1]
  exact hu.2.1

/-- Actual local map formed from the existing physical cotangent
chart, verified joint inverse-slice clock, and the same chart inverse. -/
def nativeClockChartMap (A : AT) (a : M) (u : ℝ × CR) : CR :=
  (cotExtChart a).symm (liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1)

private theorem nativeClockChart_end_coordinate (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) :
    (liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1).1 =
      chartAt E a (A.physical (u.1,u.2.proj)) := by
  have h := (A.represented_slice a u.1 u.2.proj hu.1 hu.2.2 hu.2.1).self_of_nhds
  change A.forward a (u.1,chartAt E a u.2.proj) =
    chartAt E a (A.physical (u.1,(chartAt E a).symm (chartAt E a u.2.proj))) at h
  rw [(chartAt E a).left_inv hu.1] at h
  change A.forward a (u.1,(cotExtChart a u.2).1) = _
  rwa [actual_cotangent_clock_chart_base a u.2 hu.1]

private theorem nativeClockChart_end_target (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) :
    liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1 ∈
      (cotExtChart a).target := by
  rw [cotExt_toPartialEquiv (E := E) a]
  change liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1 ∈
    (cotChart a).target
  rw [cotChart_target (E := E) a]
  refine ⟨?_,mem_univ _⟩
  rw [nativeClockChart_end_coordinate A a hu]
  exact (chartAt E a).map_source hu.2.2

theorem nativeClockChartMap_on_base (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) :
    (nativeClockChartMap A a u).proj = A.physical (u.1,u.2.proj) := by
  let w := liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1
  have hW : w ∈ (cotExtChart a).target := nativeClockChart_end_target A a hu
  have ht : (cotExtChart (E := E) a).target = (cotChart (E := E) a).target :=
    congrArg (fun e : PartialEquiv CR (Phase E) => e.target) (cotExt_toPartialEquiv (E := E) a)
  have hWc : w ∈ (cotChart (E := E) a).target := ht ▸ hW
  change ((cotExtChart a).symm w).proj = _
  calc
    _ = ((cotChart a).symm w).proj :=
      congrArg (fun z : CR => z.proj) (cotExt_symm_apply a w)
    _ = (chartAt E a).symm w.1 := cotChart_inverse_base a hWc
    _ = _ := by
      change (chartAt E a).symm
        (liftedCotangentClock (A.forward a) (A.backward a) (cotExtChart a u.2) u.1).1 = _
      rw [nativeClockChart_end_coordinate A a hu, (chartAt E a).left_inv hu.2.2]

theorem nativeClockChartMap_agrees (A : AT) (a b : M) {u : ℝ × CR}
    (ha : u ∈ nativeClockChartDomain A a) (hb : u ∈ nativeClockChartDomain A b) :
    nativeClockChartMap A a u = nativeClockChartMap A b u := by
  let f := fun m : M => A.physical (u.1,m)
  have hc : Continuous f := A.physical_continuous.comp (continuous_const.prodMk continuous_id)
  exact actual_native_cotangent_clock_same_point_of_common_slice a b u.2 f
    ha.1 hb.1 hc.continuousAt ha.2.2 hb.2.2 (A.base_clock a) (A.base_clock b)
    u.1 (nativeClockChartDomain_mark A a ha) (nativeClockChartDomain_mark A b hb)
    (A.represented_slice a u.1 u.2.proj ha.1 ha.2.2 ha.2.1)
    (A.represented_slice b u.1 u.2.proj hb.1 hb.2.2 hb.2.1)

/-- Intrinsic joint smoothness in the existing stock cotangent manifold,
not just differentiability in a selected coordinate model. -/
theorem nativeClockChartMap_smooth_at (A : AT) (a : M) {u : ℝ × CR}
    (hu : u ∈ nativeClockChartDomain A a) :
    ContMDiffAt IS IC ∞ (nativeClockChartMap A a) u := by
  have hs : u.2 ∈ (cotChart (E := E) a).source := by
    rw [cotChart_source]; exact hu.1
  have hC : ContMDiffAt IC 𝓘(ℝ,Phase E) ∞ (cotExtChart a) u.2 :=
    contMDiffAt_extChartAt' (I := IC) (n := ∞) (x := zeroCot (E := E) a) hs
  let coordIn := fun v : ℝ × CR => (v.1,cotExtChart a v.2)
  have hIn : ContMDiffAt IS 𝓘(ℝ,ℝ × Phase E) ∞ coordIn u :=
    contMDiffAt_fst.prodMk_space (hC.comp u contMDiffAt_snd)
  let mid := fun w : ℝ × Phase E => liftedCotangentClock (A.forward a) (A.backward a) w.2 w.1
  have hM : ContDiffAt ℝ ∞ mid (coordIn u) :=
    actual_joint_cotangent_clock_smooth_at (A.base_clock a).open_source
      (A.base_clock a).open_target (A.forward_smooth a) (A.backward_smooth a)
      (A.base_clock a).maps_forward (nativeClockChartDomain_mark A a hu)
  have ht : mid (coordIn u) ∈ (cotExtChart a).target := nativeClockChart_end_target A a hu
  have ho : IsOpen (cotExtChart (E := E) a).target := by
    rw [cotExt_toPartialEquiv (E := E) a]; exact (cotChart (E := E) a).open_target
  have hOut : ContMDiffAt 𝓘(ℝ,Phase E) IC ∞ (cotExtChart a).symm (mid (coordIn u)) :=
    ((contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a)) _ ht).contMDiffAt
      (ho.mem_nhds ht)
  exact hOut.comp u (hM.contMDiffAt.comp u hIn)

/-- The literal covered open submanifold of the original time–cotangent
product. No arbitrary extension is installed off the covered domain. -/
def nativeCotangentCoveredClock (A : AT) : Opens (ℝ × CR) :=
  ⟨⋃ a : M, nativeClockChartDomain A a, isOpen_iUnion (nativeClockChartDomain_open A)⟩

theorem nativeCotangentCoveredClock_has_chart (A : AT) (u : nativeCotangentCoveredClock A) :
    ∃ a : M, (u : ℝ × CR) ∈ nativeClockChartDomain A a :=
  mem_iUnion.mp u.property

def nativeCotangentFittedClock (A : AT) (u : nativeCotangentCoveredClock A) : CR :=
  nativeClockChartMap A (nativeCotangentCoveredClock_has_chart A u).choose (u : ℝ × CR)

theorem nativeCotangentFittedClock_on_every_chart (A : AT) (a : M)
    (u : nativeCotangentCoveredClock A) (hu : (u : ℝ × CR) ∈ nativeClockChartDomain A a) :
    nativeCotangentFittedClock A u = nativeClockChartMap A a (u : ℝ × CR) :=
  nativeClockChartMap_agrees A _ a (nativeCotangentCoveredClock_has_chart A u).choose_spec hu

theorem nativeCotangentFittedClock_actual_base (A : AT) (u : nativeCotangentCoveredClock A) :
    (nativeCotangentFittedClock A u).proj = A.physical (u.val.1,u.val.2.proj) := by
  obtain ⟨a,ha⟩ := nativeCotangentCoveredClock_has_chart A u
  rw [nativeCotangentFittedClock_on_every_chart A a u ha]
  exact nativeClockChartMap_on_base A a ha

/-- The fitted map is genuinely jointly C∞ on the inherited open
submanifold, and agrees on every actual source patch. -/
theorem nativeCotangentFittedClock_smooth (A : AT) :
    ContMDiff IS IC ∞ (nativeCotangentFittedClock A : nativeCotangentCoveredClock A → CR) := by
  intro u
  obtain ⟨a,ha⟩ := nativeCotangentCoveredClock_has_chart A u
  have hC : ContMDiffAt IS IC ∞ (fun v : nativeCotangentCoveredClock A =>
      nativeClockChartMap A a (v : ℝ × CR)) u :=
    (contMDiffAt_subtype_iff (I := IS) (I' := IC) (U := nativeCotangentCoveredClock A)
      (f := nativeClockChartMap A a) (x := u)).mpr (nativeClockChartMap_smooth_at A a ha)
  have ho : IsOpen ((Subtype.val : nativeCotangentCoveredClock A → ℝ × CR) ⁻¹'
      nativeClockChartDomain A a) :=
    (nativeClockChartDomain_open A a).preimage continuous_subtype_val
  have he : nativeCotangentFittedClock A =ᶠ[𝓝 u]
      fun v : nativeCotangentCoveredClock A => nativeClockChartMap A a (v : ℝ × CR) := by
    filter_upwards [ho.mem_nhds (show u ∈ ((Subtype.val : nativeCotangentCoveredClock A → ℝ × CR) ⁻¹'
      nativeClockChartDomain A a) from ha)] with v hv
    exact nativeCotangentFittedClock_on_every_chart A a v hv
  exact hC.congr_of_eventuallyEq he

theorem nativeCotangentFittedClock_unique (A : AT) (K : nativeCotangentCoveredClock A → CR)
    (hK : ∀ (a : M) (u : nativeCotangentCoveredClock A),
      (u : ℝ × CR) ∈ nativeClockChartDomain A a →
      K u = nativeClockChartMap A a (u : ℝ × CR)) :
    K = nativeCotangentFittedClock A := by
  funext u
  obtain ⟨a,ha⟩ := nativeCotangentCoveredClock_has_chart A u
  exact (hK a u ha).trans (nativeCotangentFittedClock_on_every_chart A a u ha).symm


/-- If the given physical clock starts at identity and the original
base chart clocks include their zero marks, the fitted domain contains
the entire native zero-time section. -/
theorem nativeCotangentCoveredClock_contains_zero (A : AT)
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hMark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a)
    (z : CR) : ((0 : ℝ),z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)) := by
  let a := z.proj
  have hm : z.proj ∈ (chartAt E a).source := mem_chart_source E _
  have ht : A.physical (0,z.proj) ∈ (chartAt E a).source := by rw [h₀]; exact hm
  exact mem_iUnion.mpr ⟨a,hm,hMark a z.proj hm,ht⟩

theorem nativeCotangentFittedClock_identity_at_zero (A : AT)
    (h₀ : ∀ m : M, A.physical (0,m) = m)
    (hMark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a)
    (z : CR) :
    nativeCotangentFittedClock A ⟨(0,z),nativeCotangentCoveredClock_contains_zero A h₀ hMark z⟩ = z := by
  let a := z.proj
  have hm : z.proj ∈ (chartAt E a).source := mem_chart_source E _
  have hΦ : A.physical (0,z.proj) ∈ (chartAt E a).source := by rw [h₀]; exact hm
  have hP : ((0 : ℝ),z) ∈ nativeClockChartDomain A a := ⟨hm,hMark a _ hm,hΦ⟩
  rw [nativeCotangentFittedClock_on_every_chart A a _ hP]
  let w := cotExtChart a z
  let C := A.base_clock a
  have hmark : ((0 : ℝ),w.1) ∈ A.source a := nativeClockChartDomain_mark A a hP
  obtain ⟨_,hL,_⟩ := actual_local_lift_generator C.open_source C.open_target
    C.smooth_forward C.smooth_backward C.maps_forward C.left_identity
    C.initial C.velocity_at_zero w.1 w.2 hmark
  have he : (w.1,w.2) = w := rfl
  rw [he] at hL
  have hsrc : z ∈ (cotExtChart (E := E) a).source := by
    rw [cotExt_toPartialEquiv (E := E) a]
    change z ∈ (cotChart a).source
    rw [cotChart_source]
    exact hm
  change (cotExtChart a).symm (liftedCotangentClock (A.forward a) (A.backward a) w 0) = z
  rw [hL]
  exact (cotExtChart a).left_inv hsrc

#print axioms nativeClockChartDomain_open
#print axioms nativeClockChartMap_on_base
#print axioms nativeClockChartMap_agrees
#print axioms nativeClockChartMap_smooth_at
#print axioms nativeCotangentCoveredClock_has_chart
#print axioms nativeCotangentFittedClock_on_every_chart
#print axioms nativeCotangentFittedClock_actual_base
#print axioms nativeCotangentFittedClock_smooth
#print axioms nativeCotangentFittedClock_unique
#print axioms nativeCotangentCoveredClock_contains_zero
#print axioms nativeCotangentFittedClock_identity_at_zero
end CannasHarness.Smooth.Ch18ActualCotangentLift
