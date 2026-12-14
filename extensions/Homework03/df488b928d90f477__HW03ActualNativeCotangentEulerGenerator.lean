import CannasHarness.HW03ActualNativeCotangentEulerStretch

/-! Cannas Homework 3(2): the time-zero differential of the actual
exponential stretch defines its genuine native Euler vector field; its
genuine flow derivative at every real time is the same field at the
current point. Smoothness is on the original native tangent bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1750000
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
local notation "IT" => ModelWithCorners.prod IC 𝓘(ℝ,Phase E)

/-- The genuine differential of the real-time path at zero, read in
the original cotangent tangent space, not a chosen chartwise vector. -/
def nativeCotangentEulerVector (z : CR) : TangentSpace IC z :=
  mfderiv IR IC (fun t : ℝ => nativeEulerStretch t z) 0 (1 : ℝ)

def nativeCotangentEulerSection (z : CR) : TangentBundle IC CR :=
  TotalSpace.mk' (Phase E) z (nativeCotangentEulerVector z)

/-- Read the actual arbitrary-time derivative in the actual target
cotangent chart. Its base component vanishes and its fiber component
is the derivative of the original exponential stretch. -/
theorem nativeEulerStretch_actual_time_derivative_in_chart (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (t : ℝ) :
    mfderiv IC IP (cotExtChart a) (nativeEulerStretch t z)
      (mfderiv IR IC (fun s : ℝ => nativeEulerStretch s z) t (1 : ℝ)) =
      (0, Real.exp t • (cotExtChart a z).2) := by
  let K : CR → Phase E := cotExtChart a
  let p : ℝ → CR := fun s => nativeEulerStretch s z
  let w := K z
  have hp : MDifferentiableAt IR IC p t :=
    ((nativeEulerStretch_time_smooth z) t).mdifferentiableAt (by simp)
  have ht : (p t).proj ∈ (chartAt E a).source := hz
  have hK : MDifferentiableAt IC IP K (p t) :=
    (nativeEulerStretch_chart_smooth a ht).mdifferentiableAt (by simp)
  have hRep : K ∘ p = fun s : ℝ => (w.1, Real.exp s • w.2) := by
    funext s
    exact nativeEulerStretch_in_chart s a z hz
  have hF : HasDerivAt (fun s : ℝ => (w.1, Real.exp s • w.2))
      (0, Real.exp t • w.2) t :=
    (hasDerivAt_const t w.1).prodMk ((Real.hasDerivAt_exp t).smul_const w.2)
  have hC : (mfderiv IR IP (K ∘ p) t : ℝ →L[ℝ] Phase E) =
      (mfderiv IC IP K (p t)).comp (mfderiv IR IC p t) := mfderiv_comp t hK hp
  have hM : (mfderiv IR IP (K ∘ p) t : ℝ →L[ℝ] Phase E) = fderiv ℝ (K ∘ p) t :=
    mfderiv_eq_fderiv
  have hD : fderiv ℝ (K ∘ p) t (1 : ℝ) = (0, Real.exp t • w.2) := by
    rw [hRep]
    exact hF.deriv
  exact (congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) (hC.symm.trans hM)).trans hD

theorem nativeCotangentEulerVector_in_chart (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    mfderiv IC IP (cotExtChart a) z (nativeCotangentEulerVector z) =
      (0, (cotExtChart a z).2) := by
  have he : (mfderiv IC IP (cotExtChart a) (nativeEulerStretch 0 z) : Phase E →L[ℝ] Phase E) =
      mfderiv IC IP (cotExtChart a) z :=
    mfderiv_congr_point (nativeEulerStretch_zero z)
  have h := nativeEulerStretch_actual_time_derivative_in_chart a z hz 0
  rw [Real.exp_zero,one_smul] at h
  exact (congrArg (fun L : Phase E →L[ℝ] Phase E => L (nativeCotangentEulerVector z)) he).symm.trans h

/-- The genuine all-real-time clock solves the actual autonomous
equation for the same intrinsic Euler field, at its current point. -/
theorem nativeEulerStretch_velocity (z : CR) (t : ℝ) :
    mfderiv IR IC (fun s : ℝ => nativeEulerStretch s z) t (1 : ℝ) =
      nativeCotangentEulerVector (nativeEulerStretch t z) := by
  let p : ℝ → CR := fun s => nativeEulerStretch s z
  let q : ℝ → CR := fun s => nativeEulerStretch s (nativeEulerStretch t z)
  let k : ℝ → ℝ := fun s => s+t
  have he : p ∘ k = q := by
    funext s
    exact nativeEulerStretch_add s t z
  have hk₀ : k 0 = t := zero_add t
  have hD : HasDerivAt k 1 0 := (hasDerivAt_id' (0 : ℝ)).add_const t
  have hk : MDifferentiableAt IR IR k 0 := hD.differentiableAt.mdifferentiableAt
  have hp : MDifferentiableAt IR IC p (k 0) :=
    ((nativeEulerStretch_time_smooth z) (k 0)).mdifferentiableAt (by simp)
  have hdEq : (mfderiv IR IR k 0 : ℝ →L[ℝ] ℝ) = fderiv ℝ k 0 := mfderiv_eq_fderiv
  have hK : @Eq ℝ (mfderiv IR IR k 0 (1 : ℝ)) 1 :=
    (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hdEq).trans hD.deriv
  have hP : (mfderiv IR IC p (k 0) : ℝ →L[ℝ] Phase E) = mfderiv IR IC p t :=
    mfderiv_congr_point hk₀
  have hC : (mfderiv IR IC q 0 : ℝ →L[ℝ] Phase E) =
      (mfderiv IR IC p (k 0)).comp (mfderiv IR IR k 0) :=
    (mfderiv_congr he).symm.trans (mfderiv_comp 0 hp hk)
  have hV : mfderiv IR IC q 0 (1 : ℝ) =
      mfderiv IR IC p (k 0) (mfderiv IR IR k 0 (1 : ℝ)) :=
    congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hC
  rw [hK] at hV
  exact (hV.trans (congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hP)).symm

private theorem eulerCotExt_at_projection (z : CR) :
    extChartAt IC z = cotExtChart z.proj := by
  change extChartAt IC z = extChartAt IC (zeroCot (E := E) z.proj)
  exact (FiberBundle.extChartAt (IB := IE) z).trans
    (FiberBundle.extChartAt (IB := IE) (zeroCot (E := E) z.proj)).symm

/-- This is a global smooth section of the actual tangent bundle,
using the true model-vector derivative of the cotangent chart. -/
theorem nativeCotangentEulerSection_smooth :
    ContMDiff IC IT ∞ (nativeCotangentEulerSection (E := E) (M := M)) := by
  intro z
  unfold nativeCotangentEulerSection
  rw [Bundle.contMDiffAt_section z]
  let a : M := z.proj
  let T := trivializationAt (Phase E) (TangentSpace IC) z
  let mid : Phase E → Phase E := fun w => (0,w.2)
  have hz : z.proj ∈ (chartAt E a).source := mem_chart_source E z.proj
  have hE : extChartAt IC z = cotExtChart a := eulerCotExt_at_projection z
  have hM : ContDiff ℝ ∞ mid := contDiff_const.prodMk contDiff_snd
  have hC : ContMDiffAt IC IP ∞ (mid ∘ cotExtChart a) z :=
    hM.contDiffAt.contMDiffAt.comp z (nativeEulerStretch_chart_smooth a hz)
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have he : (fun u : CR => (T (nativeCotangentEulerSection u)).2) =ᶠ[𝓝 z] mid ∘ cotExtChart a := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with u hu
    have huE : u ∈ (extChartAt IC z).source := by
      rw [hE]; exact nativeEulerStretch_chart_source a hu
    have huChart : u ∈ (chartAt (ModelProd E (Fiber E)) z).source := by
      rwa [extChartAt_source] at huE
    have huT : u ∈ T.baseSet := (TangentBundle.trivializationAt_baseSet (I := IC) z).symm ▸ huChart
    have hT : T.continuousLinearMapAt ℝ u = mfderiv IC IP (cotExtChart a) u := by
      rw [← hE]
      exact TangentBundle.continuousLinearMapAt_trivializationAt (I := IC) huChart
    change (T (TotalSpace.mk' (Phase E) u (nativeCotangentEulerVector u))).2 =
      mid (cotExtChart a u)
    rw [← T.continuousLinearMapAt_apply_of_mem ℝ huT,hT]
    exact nativeCotangentEulerVector_in_chart a u hu
  exact hC.congr_of_eventuallyEq he

#print axioms nativeEulerStretch_actual_time_derivative_in_chart
#print axioms nativeCotangentEulerVector_in_chart
#print axioms nativeEulerStretch_velocity
#print axioms nativeCotangentEulerSection_smooth
end CannasHarness.Smooth.HW03ActualCotangentEuler
