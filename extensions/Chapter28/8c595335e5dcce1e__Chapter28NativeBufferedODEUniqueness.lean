import CannasHarness.Chapter07NoncompactTimeIntegration

/-! Actual native suspended ODE uniqueness on the genuine buffered
open time interval. This compares actual trajectories, not an assumed
field/flow equivariance or an invariant cutoff. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeBufferedODEUniqueness
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06GrayTimeCutoff
open CannasHarness.Smooth.Ch06SuspendedFlowReadout
open CannasHarness.Smooth.Ch07ActualCompleteClock
open CannasHarness.Smooth.Ch07NoncompactTimeIntegration
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

def bufferedOpenClock : Set ℝ := Ioo (-(1/2) : ℝ) (3/2)

omit [IsManifold IE ∞ M] in
/-- A genuine native spatial ODE lifts to an actual autonomous
suspended integral curve; the native time and spatial derivatives are
both calculated, with no integral-curve witness supplied. -/
theorem native_buffered_lift_curve
    (W : ℝ→(q : M)→TangentSpace IE q) (gamma : ℝ→M)
    (hg : ContMDiff IR IE ∞ gamma)
    (heq : ∀ t∈bufferedOpenClock,mfderiv IR IE gamma t (1 : ℝ)=W t (gamma t)) :
    IsMIntegralCurveOn (I := IP) (fun t : ℝ ↦ (t,gamma t))
      (suspended clockCutoff W) bufferedOpenClock := by
  intro t ht
  have hd := (hg.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
  have h := (hasMFDerivAt_id (I := IR) (x := t)).prodMk hd
  rw [←modelWithCornersSelf_prod] at h
  apply (h.hasMFDerivWithinAt (s := bufferedOpenClock)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let a : ℝ := r
  apply Prod.ext
  · change a=a*clockCutoff t
    rw [clock_eq_one (show t∈Ioo (-1 : ℝ) 2 from ⟨by linarith [ht.1],by linarith [ht.2]⟩),mul_one]
  · change (mfderiv IR IE gamma t : ℝ→L[ℝ]E) a=a•(show E from W t (gamma t))
    have hs : (mfderiv IR IE gamma t : ℝ→L[ℝ]E) a=a•(mfderiv IR IE gamma t : ℝ→L[ℝ]E) (1 : ℝ) := by
      simpa only [smul_eq_mul,mul_one] using (mfderiv IR IE gamma t : ℝ→L[ℝ]E).map_smul a (1 : ℝ)
    exact hs.trans (congrArg (fun v : E ↦ a•v) (heq t ht))

variable [FiniteDimensional ℝ E] [T2Space M]
omit [FiniteDimensional ℝ E] in
/-- Native local ODE uniqueness compares TWO actual unmodified
trajectories on ONE open clock window containing all original unit
times, even if the auxiliary global cutoff itself was not invariant. -/
theorem native_buffered_trajectory_unique
    (W : ℝ→(q : M)→TangentSpace IE q)
    (hW : ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M ↦ (⟨z,(0,show E from W z.1 z.2)⟩ : TangentBundle IP (ℝ×M))))
    (gamma delta : ℝ→M) (hg : ContMDiff IR IE ∞ gamma) (hd : ContMDiff IR IE ∞ delta)
    (hgEq : ∀ t∈bufferedOpenClock,mfderiv IR IE gamma t (1 : ℝ)=W t (gamma t))
    (hdEq : ∀ t∈bufferedOpenClock,mfderiv IR IE delta t (1 : ℝ)=W t (delta t))
    (h0 : gamma 0=delta 0) : EqOn gamma delta bufferedOpenClock := by
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (I := IP) (t₀ := 0)
    (show (0 : ℝ)∈bufferedOpenClock from ⟨by norm_num,by norm_num⟩)
    ((fullSuspension_smooth W hW).of_le (by simp))
    (native_buffered_lift_curve W gamma hg hgEq) (native_buffered_lift_curve W delta hd hdEq)
    (Prod.ext rfl h0)
  intro t ht
  exact congrArg Prod.snd (h ht)

end CannasHarness.Chapter28NativeBufferedODEUniqueness
