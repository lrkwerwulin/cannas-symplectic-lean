import CannasHarness.CodexAIGCChapter30NativeIFTWeightedShellIntegral

/-! An actual smooth compactly supported extension of the form
coefficients pulled back in the genuine weighted chart. This
ordinary smooth extension does not assert Cartan closedness. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module Metric
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision

section Radius
variable {m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual compact radial extension of locally given tensor
coefficients. Outside the ball the multiplier vanishes identically. -/
def weightedRadialCoefficientExtension (ε : ℝ) (f : Model (m+1) → V)
    (z : Model (m+1)) : V := (1 - flatWeightedShellCutoff ε z) • f z

theorem weightedRadialCoefficientExtension_eq_inside {ε : ℝ} (hε : 0 < ε)
    (f : Model (m+1) → V) :
    EqOn (weightedRadialCoefficientExtension ε f) f (closedBall 0 ε) := by
  intro z hz
  have hz' : ‖z‖ ≤ ε := by simpa only [mem_closedBall,dist_zero_right] using hz
  rw [weightedRadialCoefficientExtension,flatWeightedShellCutoff_zero hε _ hz',sub_zero,one_smul]

theorem weightedRadialCoefficientExtension_eq_outside {ε : ℝ} (hε : 0 < ε)
    (f : Model (m+1) → V) {z : Model (m+1)} (hz : z ∉ closedBall 0 (2*ε)) :
    weightedRadialCoefficientExtension ε f z = 0 := by
  have hz' : 2*ε < ‖z‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using hz
  rw [weightedRadialCoefficientExtension,flatWeightedShellCutoff_one hε _ hz'.le,sub_self,zero_smul]

theorem weightedRadialCoefficientExtension_hasCompactSupport {ε : ℝ} (hε : 0 < ε)
    (f : Model (m+1) → V) :
    HasCompactSupport (weightedRadialCoefficientExtension ε f) := by
  apply (isCompact_closedBall (0 : Model (m+1)) (2*ε)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra h
  exact hz (weightedRadialCoefficientExtension_eq_outside hε f h)

theorem weightedRadialCoefficientExtension_contDiff {ε : ℝ} (hε : 0 < ε)
    {U : Set (Model (m+1))} (hU : IsOpen U)
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ U)
    {f : Model (m+1) → V} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (weightedRadialCoefficientExtension ε f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (contDiffAt_const.sub (flatWeightedShellCutoff_smooth ε).contDiffAt).smul
      (hf.contDiffAt (hU.mem_nhds hz))
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (fun h => hz (hball h))] with y hy
    exact weightedRadialCoefficientExtension_eq_outside hε f hy

end Radius

namespace NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M} {p : M} {m k : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

theorem pullbackCoefficients_contDiffOn (A : Form E M k) (hA : A.IsSmooth) :
    ContDiffOn ℝ ∞
      (show Model (m+1) → NativeAlt (Model (m+1)) k from Form.pullback (E := Model (m+1)) C.chart.symm A)
      C.chart.target := by
  intro z hz
  let H := Model (m+1)
  let T : Form H H k := Form.pullback (E := H) C.chart.symm A
  have hz' : z ∈ (chartAt H z).target := by
    rw [chartAt_self_eq,OpenPartialHomeomorph.refl_target]
    trivial
  have hf := nativePullback_isSmoothOnChart A hA C.smooth_inv C.chart.open_target z z hz' (by
    rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
    exact hz)
  have he : Form.inChart T z = T := by
    funext y
    unfold Form.inChart Form.pullback
    rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
    change (show NativeAlt H k from T y).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) (id : H → H) y) = T y
    rw [mfderiv_id]
    rfl
  change ContDiffAt ℝ ∞ (Form.inChart T z) z at hf
  rw [he] at hf
  exact hf.contDiffWithinAt

/-- Actual global ordinary smooth forms extending the given local
chart coefficients on a smaller ball are obtained, with compact
support. No assertion of global d-Cartan closedness is made. -/
theorem exists_compactSmoothCoefficientExtension
    (A : Form E M k) (hA : A.IsSmooth) :
    ∃ (ε : ℝ) (W : Model (m+1) → NativeAlt (Model (m+1)) k),
       0 < ε ∧ closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target ∧
       ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
       EqOn W (show Model (m+1) → NativeAlt (Model (m+1)) k from Form.pullback (E := Model (m+1)) C.chart.symm A) (closedBall 0 ε) := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (C.chart.open_target.mem_nhds C.zero_mem_target)
  let ε := r/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target :=
    (closedBall_subset_ball (by dsimp [ε]; linarith)).trans hsub
  let f : Model (m+1) → NativeAlt (Model (m+1)) k :=
    Form.pullback (E := Model (m+1)) C.chart.symm A
  exact ⟨ε,weightedRadialCoefficientExtension ε f,hε,hball,
    weightedRadialCoefficientExtension_contDiff hε C.chart.open_target hball
      (C.pullbackCoefficients_contDiffOn A hA),
    weightedRadialCoefficientExtension_hasCompactSupport hε f,
    weightedRadialCoefficientExtension_eq_inside hε f⟩

end NativePositiveWeightedIFTChart
end CannasHarness.Smooth.NativeCartanExcision
