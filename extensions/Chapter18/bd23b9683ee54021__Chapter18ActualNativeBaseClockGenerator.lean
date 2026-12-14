import CannasHarness.Chapter18ActualNativeCotangentIntrinsicSlice
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Cannas §18.1: derive the actual base vector field from the zero-time
derivative of the physical base clock, with no independently supplied
native vector field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- The only additional premises concern the literal zero-time base
clock and its actual chart entrances, not a native generator or a
cotangent Hamiltonian. -/
structure ActualNativeClockZero (A : AT) : Prop where
  physical_identity : ∀ m : M, A.physical (0,m) = m
  chart_mark : ∀ a m : M, m ∈ (chartAt E a).source → (0,chartAt E a m) ∈ A.source a

def nativePhysicalClockTimePath (A : AT) (m : M) : ℝ → M :=
  fun t => nativePhysicalClockSlice A t m

/-- When the physical zero slice is the identity, the true derivative
of this time path is based at the same original m. No chart supplies
this element of the stock tangent fiber. -/
def nativeBaseClockGenerator (A : AT) (m : M) : TangentSpace IE m :=
  mfderiv IR IE (nativePhysicalClockTimePath A m) 0 (1 : ℝ)

def nativeBaseClockGeneratorSection (A : AT) (m : M) : TangentBundle IE M :=
  ⟨m,nativeBaseClockGenerator A m⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativePhysicalClockTimePath_continuous (A : AT) (m : M) :
    Continuous (nativePhysicalClockTimePath A m) :=
  A.physical_continuous.comp (continuous_id.prodMk continuous_const)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual zero-time chart identity on the open germ in real time.
All arguments on this germ lie in their marked original charts. -/
private theorem physical_zero_chart_germ (A : AT) (Z : ActualNativeClockZero A) (a : M)
    {m : M} (hm : m ∈ (chartAt E a).source) :
    (∀ᶠ t in 𝓝 (0 : ℝ), nativePhysicalClockTimePath A m t ∈ (chartAt E a).source) ∧
    ((chartAt E a : M → E) ∘ nativePhysicalClockTimePath A m) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => A.forward a (t,chartAt E a m) := by
  let e := chartAt E a
  let p := nativePhysicalClockTimePath A m
  have hp₀ : p 0 ∈ e.source := by
    change A.physical (0,m) ∈ e.source
    rw [Z.physical_identity m]
    exact hm
  have hp : ContinuousAt p (0 : ℝ) := (nativePhysicalClockTimePath_continuous A m).continuousAt
  have hEnd : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ e.source :=
    hp.tendsto.eventually (e.open_source.mem_nhds hp₀)
  have ht : Continuous (fun t : ℝ => (t,e m)) := continuous_id.prodMk continuous_const
  refine ⟨hEnd,?_⟩
  filter_upwards [hEnd,
    ht.continuousAt.tendsto.eventually ((A.base_clock a).open_source.mem_nhds
      (Z.chart_mark a m hm))] with t htEnd htMark
  have h := (A.represented_slice a t m hm htEnd htMark).self_of_nhds
  change A.forward a (t,e m) = e (A.physical (t,e.symm (e m))) at h
  rw [e.left_inv hm] at h
  exact h.symm

theorem nativePhysicalClockTimePath_smooth_at_zero (A : AT) (Z : ActualNativeClockZero A)
    (m : M) : ContMDiffAt IR IE ∞ (nativePhysicalClockTimePath A m) 0 := by
  let e := chartAt E m
  let p := nativePhysicalClockTimePath A m
  let k := fun t : ℝ => A.forward m (t,e m)
  have hm : m ∈ e.source := mem_chart_source E m
  obtain ⟨hEnd,hRep⟩ := physical_zero_chart_germ A Z m hm
  have hG : p =ᶠ[𝓝 (0 : ℝ)] e.symm ∘ k := by
    filter_upwards [hEnd,hRep] with t ht htEq
    change e (p t) = k t at htEq
    change p t = e.symm (k t)
    rw [← htEq,e.left_inv ht]
  have hmark : ((0 : ℝ),e m) ∈ A.source m := Z.chart_mark m m hm
  have hF : ContDiffAt ℝ ∞ k 0 :=
    ((A.forward_smooth m _ hmark).contDiffAt ((A.base_clock m).open_source.mem_nhds hmark)).comp
      0 (contDiffAt_id.prodMk contDiffAt_const)
  have hk₀ : k 0 = e m := (A.base_clock m).initial _ hmark
  have hE : ContMDiffAt IE IE ∞ e.symm (k 0) := by
    rw [hk₀]
    exact (contMDiffOn_chart_symm (I := IE) (n := ∞) (x := m)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hm))
  exact (hE.comp 0 hF.contMDiffAt).congr_of_eventuallyEq hG

/-- A genuinely differentiated time curve gives the native tangent
element, and its true chart transform is the given coordinate zero
velocity, not merely a matching value in a chart facade. -/
theorem nativeBaseClockGenerator_chart (A : AT) (Z : ActualNativeClockZero A) (a : M)
    {m : M} (hm : m ∈ (chartAt E a).source) :
    mfderiv IE IE (chartAt E a) m (nativeBaseClockGenerator A m) =
      A.generator a (chartAt E a m) := by
  let e := chartAt E a
  let p := nativePhysicalClockTimePath A m
  let k := fun t : ℝ => A.forward a (t,e m)
  have hp₀ : p 0 = m := Z.physical_identity m
  have hp : MDifferentiableAt IR IE p 0 :=
    (nativePhysicalClockTimePath_smooth_at_zero A Z m).mdifferentiableAt (by simp)
  have he : MDifferentiableAt IE IE e m := (mdifferentiable_chart (I := IE) a).mdifferentiableAt hm
  have he' : MDifferentiableAt IE IE e (p 0) := by rw [hp₀]; exact he
  have hde : (mfderiv IE IE e (p 0) : E →L[ℝ] E) = mfderiv IE IE e m :=
    mfderiv_congr_point hp₀
  have hc : (mfderiv IR IE (e ∘ p) 0 : ℝ →L[ℝ] E) =
      (mfderiv IE IE e m).comp (mfderiv IR IE p 0) :=
    (mfderiv_comp (0 : ℝ) he' hp).trans
      (congrArg (fun L : E →L[ℝ] E => L.comp (mfderiv IR IE p 0)) hde)
  have hG : e ∘ p =ᶠ[𝓝 (0 : ℝ)] k := (physical_zero_chart_germ A Z a hm).2
  have hG' : (mfderiv IR IE (e ∘ p) 0 : ℝ →L[ℝ] E) = mfderiv IR IE k 0 :=
    hG.mfderiv_eq
  have hk : HasDerivAt k (A.generator a (e m)) 0 :=
    (A.base_clock a).velocity_at_zero _ (Z.chart_mark a m hm)
  have hK : (mfderiv IR IE k 0 : ℝ →L[ℝ] E) = fderiv ℝ k 0 :=
    mfderiv_eq_fderiv
  have hF : mfderiv IR IE k 0 (1 : ℝ) = A.generator a (e m) :=
    (congrArg (fun L : ℝ →L[ℝ] E => L 1) hK).trans hk.deriv
  change mfderiv IE IE e m (mfderiv IR IE p 0 (1 : ℝ)) = _
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) (hc.symm.trans hG')).trans hF

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- In the original named zero-time coordinate mark the representative
is smooth because it equals the true time partial of the jointly
smooth forward base clock on a neighborhood of that mark. -/
theorem actualBaseClockGenerator_contDiffAt_chart_mark (A : AT) (a : M) {x : E}
    (hx : ((0 : ℝ),x) ∈ A.source a) : ContDiffAt ℝ ∞ (A.generator a) x := by
  let F := A.forward a
  let mark := fun y : E => ((0 : ℝ),y)
  have hm : ContDiffAt ℝ ∞ mark x := contDiffAt_const.prodMk contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fun y : E => fderiv ℝ F (mark y)) x :=
    (((A.forward_smooth a _ hx).contDiffAt
      ((A.base_clock a).open_source.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).comp x hm
  have hT : ContDiffAt ℝ ∞ (fun y : E => temporal F (0,y)) x :=
    hd.clm_apply contDiffAt_const
  have he : A.generator a =ᶠ[𝓝 x] fun y : E => temporal F (0,y) := by
    filter_upwards [hm.continuousAt.tendsto.eventually
      ((A.base_clock a).open_source.mem_nhds hx)] with y hy
    have ho := ((A.forward_smooth a _ hy).contDiffAt
      ((A.base_clock a).open_source.mem_nhds hy)).differentiableAt (by simp)
    exact ((A.base_clock a).velocity_at_zero y hy).unique (temporal_hasDerivAt_slice ho)
  exact hT.congr_of_eventuallyEq he

theorem nativeBaseClockGeneratorSection_smooth (A : AT) (Z : ActualNativeClockZero A) :
    ContMDiff IE IB ∞ (nativeBaseClockGeneratorSection A) := by
  intro m
  change ContMDiffAt IE IB ∞ (fun x => TotalSpace.mk' E x (nativeBaseClockGenerator A x)) m
  rw [Bundle.contMDiffAt_section m]
  let e := chartAt E m
  let T := trivializationAt E (TangentSpace IE) m
  have hm : m ∈ e.source := mem_chart_source E m
  have hc : ContMDiffAt IE IE ∞ e m := contMDiffAt_extChartAt (I := IE) (x := m)
  have hg : ContMDiffAt IE IE ∞ (A.generator m ∘ e) m :=
    (actualBaseClockGenerator_contDiffAt_chart_mark A m (Z.chart_mark m m hm)).contMDiffAt.comp m hc
  have he : (fun y : M => (T (nativeBaseClockGeneratorSection A y)).2) =ᶠ[𝓝 m]
      A.generator m ∘ e := by
    filter_upwards [e.open_source.mem_nhds hm] with y hy
    have hyT : y ∈ T.baseSet := (TangentBundle.trivializationAt_baseSet (I := IE) m).symm ▸ hy
    have hT : T.continuousLinearMapAt ℝ y = mfderiv IE IE e y :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hy
    change (T (TotalSpace.mk' E y (nativeBaseClockGenerator A y))).2 = A.generator m (e y)
    rw [← T.continuousLinearMapAt_apply_of_mem ℝ hyT, hT]
    exact nativeBaseClockGenerator_chart A Z m hy
  exact hg.congr_of_eventuallyEq he

#print axioms nativePhysicalClockTimePath_continuous
#print axioms nativePhysicalClockTimePath_smooth_at_zero
#print axioms nativeBaseClockGenerator_chart
#print axioms actualBaseClockGenerator_contDiffAt_chart_mark
#print axioms nativeBaseClockGeneratorSection_smooth
end CannasHarness.Smooth.Ch18ActualCotangentLift
