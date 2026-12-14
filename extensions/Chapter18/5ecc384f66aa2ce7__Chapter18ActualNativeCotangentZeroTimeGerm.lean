import CannasHarness.Chapter18ActualNativeCotangentClockHamiltonian
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Cannas §18.1: the actual fitted cotangent clock gives one native
time-zero velocity on the real open time germ. Its true tangent
projection is the previously constructed base vector, so evaluation
of the literal tautological 1-form gives the verified scalar H. -/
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IC
local notation "AT" => ActualNativeBaseClockAtlas E M

/-- The real times for which the actual fitted map at this original
cotangent point is defined. -/
def nativeCotangentFittedTimeSource (A : AT) (z : CR) : Opens ℝ :=
  ⟨(fun t : ℝ => (t,z)) ⁻¹' (nativeCotangentCoveredClock A : Set (ℝ × CR)),
    (nativeCotangentCoveredClock A).isOpen.preimage (continuous_id.prodMk continuous_const)⟩

def nativeCotangentFittedTimePath (A : AT) (z : CR) (t : nativeCotangentFittedTimeSource A z) : CR :=
  nativeCotangentFittedClock A ⟨(t.val,z),t.property⟩

theorem nativeCotangentFittedTimeSource_contains_zero (A : AT) (Z : ActualNativeClockZero A) (z : CR) :
    (0 : ℝ) ∈ (nativeCotangentFittedTimeSource A z : Set ℝ) :=
  nativeCotangentCoveredClock_contains_zero A Z.physical_identity Z.chart_mark z

theorem nativeCotangentFittedTimePath_at_zero (A : AT) (Z : ActualNativeClockZero A) (z : CR) :
    nativeCotangentFittedTimePath A z ⟨0,nativeCotangentFittedTimeSource_contains_zero A Z z⟩ = z :=
  nativeCotangentFittedClock_identity_at_zero A Z.physical_identity Z.chart_mark z

/-- A real-time representative of the identical fitted germ. The
fitted path is used only with its true open-domain witness. -/
def IsNativeCotangentFittedTimeZeroGerm (A : AT) (z : CR) (p : ℝ → CR) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∃ s : nativeCotangentFittedTimeSource A z,
    s.val = t ∧ p t = nativeCotangentFittedTimePath A z s

def nativeCotangentClockChartTimePath (A : AT) (a : M) (z : CR) : ℝ → CR :=
  fun t => nativeClockChartMap A a (t,z)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeCotangentClockChart_zero_mark (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    ((0 : ℝ),z) ∈ nativeClockChartDomain A a := by
  refine ⟨hz,Z.chart_mark a z.proj hz,?_⟩
  change A.physical (0,z.proj) ∈ (chartAt E a).source
  rw [Z.physical_identity]
  exact hz

theorem nativeCotangentClockChart_source_near_zero (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (t,z) ∈ nativeClockChartDomain A a := by
  have hC : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  exact hC.continuousAt.tendsto.eventually ((nativeClockChartDomain_open A a).mem_nhds
    (nativeCotangentClockChart_zero_mark A Z a hz))

theorem nativeCotangentClockChartTimePath_fitted_germ (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    IsNativeCotangentFittedTimeZeroGerm A z (nativeCotangentClockChartTimePath A a z) := by
  filter_upwards [nativeCotangentClockChart_source_near_zero A Z a hz] with t ht
  have ht' : (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)) :=
    mem_iUnion.mpr ⟨a,ht⟩
  exact ⟨⟨t,ht'⟩,rfl,(nativeCotangentFittedClock_on_every_chart A a ⟨(t,z),ht'⟩ ht).symm⟩

theorem nativeCotangentClockChartTimePath_at_zero (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    nativeCotangentClockChartTimePath A a z 0 = z := by
  let u : nativeCotangentCoveredClock A :=
    ⟨(0,z),nativeCotangentCoveredClock_contains_zero A Z.physical_identity Z.chart_mark z⟩
  exact (nativeCotangentFittedClock_on_every_chart A a u
    (nativeCotangentClockChart_zero_mark A Z a hz)).symm.trans
    (nativeCotangentFittedClock_identity_at_zero A Z.physical_identity Z.chart_mark z)

theorem nativeCotangentClockChartTimePath_smooth_zero (A : AT) (Z : ActualNativeClockZero A)
    (a : M) {z : CR} (hz : z.proj ∈ (chartAt E a).source) :
    ContMDiffAt IR IC ∞ (nativeCotangentClockChartTimePath A a z) 0 := by
  have hC : ContMDiffAt IR IS ∞ (fun t : ℝ => (t,z)) 0 :=
    contMDiffAt_id.prodMk contMDiffAt_const
  exact (nativeClockChartMap_smooth_at A a
    (nativeCotangentClockChart_zero_mark A Z a hz)).comp 0 hC

/-- One native tangent element at each original cotangent point. Its
definition uses a real representative at time zero; the next result
proves that every representative of the actual fitted germ gives
exactly the same tangent vector. -/
def nativeCotangentClockLiftVector (A : AT) (z : CR) : TangentSpace IC z :=
  mfderiv IR IC (nativeCotangentClockChartTimePath A z.proj z) 0 (1 : ℝ)

def nativeCotangentClockLiftVectorSection (A : AT) (z : CR) : TangentBundle IC CR :=
  ⟨z,nativeCotangentClockLiftVector A z⟩

theorem nativeCotangentFittedTimeZeroGerm_velocity
    (A : AT) (Z : ActualNativeClockZero A) (z : CR) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeZeroGerm A z p) :
    p 0 = z ∧ ContMDiffAt IR IC ∞ p 0 ∧
      (mfderiv IR IC p 0 (1 : ℝ) : Phase E) = nativeCotangentClockLiftVector A z := by
  let q := nativeCotangentClockChartTimePath A z.proj z
  have hz : z.proj ∈ (chartAt E z.proj).source := mem_chart_source E z.proj
  have hq : IsNativeCotangentFittedTimeZeroGerm A z q :=
    nativeCotangentClockChartTimePath_fitted_germ A Z z.proj hz
  have he : p =ᶠ[𝓝 (0 : ℝ)] q := by
    filter_upwards [hp,hq] with t ht ht'
    obtain ⟨s,hs,hps⟩ := ht
    obtain ⟨u,hu,hqu⟩ := ht'
    have hsu : s = u := Subtype.ext (hs.trans hu.symm)
    exact hps.trans ((congrArg (nativeCotangentFittedTimePath A z) hsu).trans hqu.symm)
  have hD : (mfderiv IR IC p 0 : ℝ →L[ℝ] Phase E) = mfderiv IR IC q 0 :=
    he.mfderiv_eq
  exact ⟨he.self_of_nhds.trans (nativeCotangentClockChartTimePath_at_zero A Z z.proj hz),
    (nativeCotangentClockChartTimePath_smooth_zero A Z z.proj hz).congr_of_eventuallyEq he,
    congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hD⟩

theorem nativeCotangentClockLiftVector_actual_projection (A : AT) (Z : ActualNativeClockZero A)
    (z : CR) :
    mfderiv IC IE (fun u : CR => u.proj) z (nativeCotangentClockLiftVector A z) =
      nativeBaseClockGenerator A z.proj := by
  let a := z.proj
  let p := nativeCotangentClockChartTimePath A a z
  let pr := fun u : CR => u.proj
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have h₀ : p 0 = z := nativeCotangentClockChartTimePath_at_zero A Z a hz
  have hp : MDifferentiableAt IR IC p 0 :=
    (nativeCotangentClockChartTimePath_smooth_zero A Z a hz).mdifferentiableAt (by simp)
  have hpr : ContMDiffAt IC IE ∞ pr z :=
    Bundle.contMDiffAt_proj (fun x : M => CotFiber (E := E) x)
  have hpr₀ : MDifferentiableAt IC IE pr (p 0) := by
    rw [h₀]
    exact hpr.mdifferentiableAt (by simp)
  have hDp : (mfderiv IC IE pr (p 0) : Phase E →L[ℝ] E) = mfderiv IC IE pr z :=
    mfderiv_congr_point h₀
  have hC : (mfderiv IR IE (pr ∘ p) 0 : ℝ →L[ℝ] E) =
      (mfderiv IC IE pr z).comp (mfderiv IR IC p 0) :=
    (mfderiv_comp (0 : ℝ) hpr₀ hp).trans
      (congrArg (fun D : Phase E →L[ℝ] E => D.comp (mfderiv IR IC p 0)) hDp)
  have he : pr ∘ p =ᶠ[𝓝 (0 : ℝ)] nativePhysicalClockTimePath A z.proj := by
    filter_upwards [nativeCotangentClockChart_source_near_zero A Z a hz] with t ht
    exact nativeClockChartMap_on_base A a ht
  have hD : (mfderiv IR IE (pr ∘ p) 0 : ℝ →L[ℝ] E) =
      mfderiv IR IE (nativePhysicalClockTimePath A z.proj) 0 := he.mfderiv_eq
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) (hC.symm.trans hD)

/-- The tautological covector at the actual cotangent point is its
native covector composed with the actual bundle projection derivative. -/
def nativeCotangentClockTautological (z : CR) : TangentSpace IC z →L[ℝ] ℝ :=
  z.snd.comp (mfderiv IC IE (fun u : CR => u.proj) z)

theorem nativeCotangentClockTautological_lift_pairing (A : AT) (Z : ActualNativeClockZero A)
    (z : CR) :
    nativeCotangentClockTautological z (nativeCotangentClockLiftVector A z) =
      nativeCotangentClockHamiltonian A z := by
  change z.snd (mfderiv IC IE (fun u : CR => u.proj) z (nativeCotangentClockLiftVector A z)) =
    z.snd (nativeBaseClockGenerator A z.proj)
  rw [nativeCotangentClockLiftVector_actual_projection A Z z]

#print axioms nativeCotangentFittedTimeSource_contains_zero
#print axioms nativeCotangentFittedTimePath_at_zero
#print axioms nativeCotangentClockChartTimePath_fitted_germ
#print axioms nativeCotangentClockChartTimePath_smooth_zero
#print axioms nativeCotangentFittedTimeZeroGerm_velocity
#print axioms nativeCotangentClockLiftVector_actual_projection
#print axioms nativeCotangentClockTautological_lift_pairing
end CannasHarness.Smooth.Ch18ActualCotangentLift
