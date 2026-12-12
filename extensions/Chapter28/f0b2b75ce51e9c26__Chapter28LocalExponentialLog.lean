import CannasHarness.Chapter28CalibratedExponential
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse

/-! Construct an actual native smooth local inverse for the ACTUAL
calibrated exponential, using native charts and the ordinary inverse function
theorem. No local logarithm or local group-coordinate theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28LocalExponentialLog
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28CalibratedExponential
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "I" => 𝓘(ℝ,D)

/-- Actual local exponential chart, retaining the original native atlas. -/
structure LocalExponentialLog (e : CalibratedExponential D G) where
  chart : OpenPartialHomeomorph D G
  source_zero : (0 : D) ∈ chart.source
  exp_eq : EqOn chart e.exp chart.source
  smooth : ContMDiffOn I I ∞ chart chart.source
  inverse_smooth : ContMDiffOn I I ∞ chart.symm chart.target

/-- The local logarithm is CONSTRUCTED natively, not supplied. -/
theorem exists_localExponentialLog (e : CalibratedExponential D G) :
    Nonempty (LocalExponentialLog e) := by
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  let c := chartAt D (1 : G)
  have hc : (1 : G) ∈ c.source := mem_chart_source D 1
  let V := e.exp ⁻¹' c.source
  have hV : IsOpen V := c.open_source.preimage e.smooth.continuous
  have h0 : (0 : D) ∈ V := by change e.exp 0 ∈ c.source; rw [e.zero]; exact hc
  let f : D → D := c ∘ e.exp
  have hf : ContDiffOn ℝ ∞ f V :=
    ((show ContMDiffOn I I ∞ c c.source from contMDiffOn_chart).comp e.smooth.contMDiffOn
      (fun _ hx ↦ hx)).contDiffOn
  have hf0 : ContDiffAt ℝ ∞ f 0 := (hf 0 h0).contDiffAt (hV.mem_nhds h0)
  have hcd : c.MDifferentiable I I := mdifferentiable_chart 1
  let A : D ≃L[ℝ] D := hcd.mfderiv hc
  have hDf : fderiv ℝ f 0 = A.toContinuousLinearMap := by
    have h := mfderiv_comp (f := e.exp) (g := c) 0
      (show MDifferentiableAt I I c (e.exp 0) by rw [e.zero]; exact hcd.mdifferentiableAt hc)
      (e.smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ f 0 = (mfderiv I I c (e.exp 0)).comp (show D →L[ℝ] D from mfderiv I I e.exp 0) at h
    rw [e.derivative_zero,e.zero,ContinuousLinearMap.comp_id] at h
    exact h
  have hDer : HasFDerivAt f A.toContinuousLinearMap 0 := by
    rw [← hDf]
    exact (hf0.differentiableAt (by simp)).hasFDerivAt
  let a₀ := hf0.toOpenPartialHomeomorph f hDer (by simp)
  let a := a₀.restrOpen V hV
  have ha0 : (0 : D) ∈ a.source := ⟨hf0.mem_toOpenPartialHomeomorph_source hDer (by simp),h0⟩
  let d := a.trans c.symm
  have hd0 : (0 : D) ∈ d.source := by
    refine ⟨ha0,?_⟩
    change c (e.exp 0) ∈ c.target
    rw [e.zero]
    exact c.map_source hc
  have heq : EqOn d e.exp d.source := by
    intro x hx
    change c.symm (c (e.exp x)) = e.exp x
    exact c.left_inv hx.1.2
  have hdF : ContMDiffOn I I ∞ d d.source := by
    have hA : ContMDiffOn I I ∞ a d.source :=
      (hf.mono (fun _ hx ↦ hx.1.2)).contMDiffOn
    exact (show ContMDiffOn I I ∞ c.symm c.target from contMDiffOn_chart_symm).comp hA (fun _ hx ↦ hx.2)
  have hevent : (d : D → G) =ᶠ[nhds (0 : D)] e.exp :=
    Filter.eventuallyEq_of_mem (d.open_source.mem_nhds hd0) heq
  have hid : (ContinuousLinearEquiv.refl ℝ D).toContinuousLinearMap = mfderiv I I d 0 := by
    rw [hevent.mfderiv_eq]
    exact e.derivative_zero.symm
  obtain ⟨b,hb,hsub,hba,hbF,hbI⟩ :=
    exists_smooth_inverse_shrink d 0 hd0 hdF (ContinuousLinearEquiv.refl ℝ D) hid
  exact ⟨⟨b,hb,fun x hx ↦ (hba hx).trans (heq (hsub hx)),hbF,hbI⟩⟩

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The actual chart is centered at the ACTUAL identity. -/
theorem LocalExponentialLog.chart_zero {e : CalibratedExponential D G} (L : LocalExponentialLog e) :
    L.chart 0 = 1 := (L.exp_eq L.source_zero).trans e.zero

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem LocalExponentialLog.one_mem {e : CalibratedExponential D G} (L : LocalExponentialLog e) :
    (1 : G) ∈ L.chart.target := by
  rw [← L.chart_zero]
  exact L.chart.map_source L.source_zero

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem LocalExponentialLog.log_one {e : CalibratedExponential D G} (L : LocalExponentialLog e) :
    L.chart.symm 1 = 0 := by
  rw [← L.chart_zero]
  exact L.chart.left_inv L.source_zero

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Actual exponential of the actual native local logarithm recovers g. -/
theorem LocalExponentialLog.exp_log {e : CalibratedExponential D G} (L : LocalExponentialLog e)
    {g : G} (hg : g ∈ L.chart.target) : e.exp (L.chart.symm g) = g :=
  (L.exp_eq (L.chart.map_target hg)).symm.trans (L.chart.right_inv hg)

end CannasHarness.Chapter28LocalExponentialLog
