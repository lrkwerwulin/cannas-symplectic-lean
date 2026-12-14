import CannasHarness.Chapter18ActualNativeCotangentZeroTimeGerm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! Cannas Homework 3(2): the true exponential stretch on the
original cotangent bundle is a jointly smooth all-time family of
diffeomorphisms, with its literal group law and actual chart formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "IS" => ModelWithCorners.prod IR IC
local notation "IQ" => 𝓘(ℝ,ℝ × Phase E)
local notation "D" => Fiber E

/-- The book's literal exponential clock on the actual cotangent
total space, fixing the true base point and scaling its true covector. -/
def nativeEulerStretch (t : ℝ) (z : CR) : CR :=
  let p : D := z.snd
  ⟨z.proj, Real.exp t • p⟩

def eulerStretchCoordinate (w : ℝ × Phase E) : Phase E :=
  (w.2.1, Real.exp w.1 • w.2.2)

theorem eulerStretchCoordinate_smooth : ContDiff ℝ ∞ (eulerStretchCoordinate (E := E)) := by
  have h₁ : ContDiff ℝ ∞ (fun w : ℝ × Phase E => w.2.1) := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ (fun w : ℝ × Phase E => w.2.2) := contDiff_snd.comp contDiff_snd
  have hS : ContDiff ℝ ∞ (fun w : ℝ × Phase E => Real.exp w.1) :=
    Real.contDiff_exp.comp contDiff_fst
  exact h₁.prodMk (hS.smul h₂)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerStretch_base (t : ℝ) (z : CR) : (nativeEulerStretch t z).proj = z.proj := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerStretch_zero (z : CR) : nativeEulerStretch 0 z = z := by
  rcases z with ⟨x,p⟩
  let v : D := p
  have h : Real.exp 0 • v = v := by rw [Real.exp_zero,one_smul]
  exact congrArg (fun w : D => (⟨x,w⟩ : CR)) h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeEulerStretch_add (s t : ℝ) (z : CR) :
    nativeEulerStretch (s+t) z = nativeEulerStretch s (nativeEulerStretch t z) := by
  rcases z with ⟨x,p⟩
  let v : D := p
  have h : Real.exp (s+t) • v = Real.exp s • (Real.exp t • v) := by
    rw [Real.exp_add,mul_smul]
  exact congrArg (fun w : D => (⟨x,w⟩ : CR)) h

theorem nativeEulerStretch_chart_source (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) : z ∈ (cotExtChart (E := E) a).source := by
  rw [cotExt_toPartialEquiv]
  change z ∈ (cotChart a).source
  rw [cotChart_source]
  exact hz

theorem nativeEulerStretch_chart_smooth (a : M) {z : CR}
    (hz : z.proj ∈ (chartAt E a).source) :
    ContMDiffAt IC IP ∞ (cotExtChart a) z := by
  have hs : z ∈ (cotChart (E := E) a).source := by rw [cotChart_source]; exact hz
  exact contMDiffAt_extChartAt' (I := IC) (x := zeroCot (E := E) a) hs

theorem nativeEulerStretch_in_chart (t : ℝ) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    cotExtChart a (nativeEulerStretch t z) = eulerStretchCoordinate (t,cotExtChart a z) := by
  let w : CR := nativeEulerStretch t z
  have hw : w.proj ∈ (chartAt E a).source := hz
  have h₀ := (cotExt_apply a z).trans (cotChart_explicit a z hz)
  have h₁ := (cotExt_apply a w).trans (cotChart_explicit a w hw)
  change cotExtChart a w = eulerStretchCoordinate (t,cotExtChart a z)
  rw [h₀,h₁]
  let b : E →L[ℝ] E := mfderiv IE IE (chartAt E a).symm (chartAt E a z.proj)
  let p : D := z.snd
  change (chartAt E a z.proj, (Real.exp t • p).comp b) =
    (chartAt E a z.proj, Real.exp t • (p.comp b))
  refine Prod.ext rfl ?_
  ext x
  rfl

/-- True joint smoothness on the entire product of real times with
the original cotangent manifold; there is no supplied clock domain. -/
theorem nativeEulerStretch_joint_smooth :
    ContMDiff IS IC ∞ (fun u : ℝ × CR => nativeEulerStretch u.1 u.2) := by
  intro u
  let a : M := u.2.proj
  let K := cotExtChart (E := E) a
  let coordIn := fun v : ℝ × CR => (v.1, K v.2)
  let mid : ℝ × Phase E → Phase E := eulerStretchCoordinate
  let T := fun v : ℝ × CR => nativeEulerStretch v.1 v.2
  have hz : u.2.proj ∈ (chartAt E a).source := mem_chart_source E u.2.proj
  have hK : ContMDiffAt IC IP ∞ K u.2 := nativeEulerStretch_chart_smooth a hz
  have hIn : ContMDiffAt IS IQ ∞ coordIn u :=
    contMDiffAt_fst.prodMk_space (hK.comp u contMDiffAt_snd)
  have hM : ContMDiffAt IQ IP ∞ mid (coordIn u) := eulerStretchCoordinate_smooth.contDiffAt.contMDiffAt
  have he : K (T u) = mid (coordIn u) := nativeEulerStretch_in_chart u.1 a u.2 hz
  have ht : mid (coordIn u) ∈ K.target := by
    rw [← he]
    exact K.map_source (nativeEulerStretch_chart_source a (z := T u) hz)
  have ho : IsOpen K.target := by
    change IsOpen (cotExtChart (E := E) a).target
    rw [cotExt_toPartialEquiv]; exact (cotChart (E := E) a).open_target
  have hOut : ContMDiffAt IP IC ∞ K.symm (mid (coordIn u)) :=
    ((contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (zeroCot (E := E) a))
      _ ht).contMDiffAt (ho.mem_nhds ht)
  have hC : ContMDiffAt IS IC ∞ (K.symm ∘ mid ∘ coordIn) u := hOut.comp u (hM.comp u hIn)
  have hp : Continuous (fun v : CR => v.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hbp : Continuous (fun v : ℝ × CR => v.2.proj) := hp.comp continuous_snd
  have hg : T =ᶠ[𝓝 u] K.symm ∘ mid ∘ coordIn := by
    filter_upwards [hbp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with v hv
    have hs : T v ∈ K.source := nativeEulerStretch_chart_source a (z := T v) hv
    have hf : K (T v) = mid (coordIn v) := nativeEulerStretch_in_chart v.1 a v.2 hv
    change T v = K.symm (mid (coordIn v))
    exact (K.left_inv hs).symm.trans (congrArg K.symm hf)
  exact hC.congr_of_eventuallyEq hg

theorem nativeEulerStretch_time_smooth (z : CR) :
    ContMDiff IR IC ∞ (fun t : ℝ => nativeEulerStretch t z) := by
  have hin : ContMDiff IR IS ∞ (fun t : ℝ => (t,z)) := contMDiff_id.prodMk contMDiff_const
  exact nativeEulerStretch_joint_smooth.comp hin

theorem nativeEulerStretch_space_smooth (t : ℝ) :
    ContMDiff IC IC ∞ (nativeEulerStretch (E := E) (M := M) t) := by
  have hin : ContMDiff IC IS ∞ (fun z : CR => (t,z)) := contMDiff_const.prodMk contMDiff_id
  exact nativeEulerStretch_joint_smooth.comp hin

def nativeEulerStretchDiffeomorph (t : ℝ) : CR ≃ₘ⟮IC,IC⟯ CR where
  toFun := nativeEulerStretch t
  invFun := nativeEulerStretch (-t)
  left_inv z := by
    simpa only [neg_add_cancel,nativeEulerStretch_zero] using
      (nativeEulerStretch_add (-t) t z).symm
  right_inv z := by
    simpa only [add_neg_cancel,nativeEulerStretch_zero] using
      (nativeEulerStretch_add t (-t) z).symm
  contMDiff_toFun := nativeEulerStretch_space_smooth t
  contMDiff_invFun := nativeEulerStretch_space_smooth (-t)

#print axioms nativeEulerStretch_in_chart
#print axioms nativeEulerStretch_joint_smooth
#print axioms nativeEulerStretch_time_smooth
#print axioms nativeEulerStretchDiffeomorph
#print axioms nativeEulerStretch_zero
#print axioms nativeEulerStretch_add
end CannasHarness.Smooth.HW03ActualCotangentEuler
