import CannasHarness.Chapter27ActualInvariantPositiveMetric
import CannasHarness.Chapter27NativeMetricCopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
open scoped Manifold ContDiff InnerProductSpace
namespace CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Smooth.Ch27MetricCopy

variable {Y H : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
variable (ρ : H→* (Y≃L[ℝ]Y)) (hρ : Continuous (fun g : H↦(ρ g).toContinuousLinearMap))

/-- A genuine continuous linear equivalence between the unchanged
original transverse norm and a separate actual Haar-metric copy. -/
def actualHaarNormalCoord : Y≃L[ℝ]MetricCopy (actualHaarMetric ρ hρ) :=
  (copyLinearEquiv (actualHaarMetric ρ hρ)).symm.toContinuousLinearEquiv

def actualHaarNormalSquare (y : Y) : ℝ := (actualHaarMetric ρ hρ).bilinear y y

theorem actualHaarNormalSquare_eq_norm_sq (y : Y) :
    actualHaarNormalSquare ρ hρ y=‖actualHaarNormalCoord ρ hρ y‖^2 :=
  (copy_inner (actualHaarMetric ρ hρ) (actualHaarNormalCoord ρ hρ y)
    (actualHaarNormalCoord ρ hρ y)).symm.trans (real_inner_self_eq_norm_sq _)

theorem actualHaarNormalSquare_contDiff : ContDiff ℝ ∞ (actualHaarNormalSquare ρ hρ) := by
  let e := (actualHaarNormalCoord ρ hρ).toContinuousLinearMap
  have ht : ContDiff ℝ ∞ (fun y : Y↦⟪e y,e y⟫_ℝ) := ContDiff.inner ℝ e.contDiff e.contDiff
  exact ht

theorem actualHaarNormalSquare_invariant (g : H) (y : Y) :
    actualHaarNormalSquare ρ hρ (ρ g y)=actualHaarNormalSquare ρ hρ y :=
  actualHaarMetric_invariant ρ hρ g y y

/-- Literal cutoff depending on the actual smooth positive quadratic
form. No radial symmetry of a noncanonical bump instance is assumed. -/
def actualHaarNormalCutoff (r : ℝ) (y : Y) : ℝ :=
  Real.smoothTransition (((r/2)^2-actualHaarNormalSquare ρ hρ y)/((r/2)^2-(r/4)^2))

theorem actualHaarNormalCutoff_contDiff (r : ℝ) :
    ContDiff ℝ ∞ (actualHaarNormalCutoff ρ hρ r) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (actualHaarNormalSquare_contDiff ρ hρ)).div_const _)

theorem actualHaarNormalCutoff_invariant (r : ℝ) (g : H) (y : Y) :
    actualHaarNormalCutoff ρ hρ r (ρ g y)=actualHaarNormalCutoff ρ hρ r y := by
  simp only [actualHaarNormalCutoff,actualHaarNormalSquare_invariant]

theorem actualHaarNormalCutoff_one (r : ℝ) (hr : 0<r) (y : Y)
    (hy : ‖actualHaarNormalCoord ρ hρ y‖≤r/4) :
    actualHaarNormalCutoff ρ hρ r y=1 := by
  have hd : 0<(r/2)^2-(r/4)^2 := by nlinarith [sq_pos_of_pos hr]
  have hY := (sq_le_sq₀ (norm_nonneg (actualHaarNormalCoord ρ hρ y)) (by positivity : 0≤r/4)).2 hy
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div hd,actualHaarNormalSquare_eq_norm_sq]
  linarith

theorem actualHaarNormalCutoff_support (r : ℝ) (hr : 0<r) :
    tsupport (actualHaarNormalCutoff ρ hρ r)⊆
      actualHaarNormalCoord ρ hρ ⁻¹' closedBall 0 (r/2) := by
  let K := actualHaarNormalCoord ρ hρ ⁻¹' closedBall 0 (r/2)
  have hK : IsClosed K := isClosed_closedBall.preimage (actualHaarNormalCoord ρ hρ).continuous
  apply closure_minimal _ hK
  intro y hy
  let v := actualHaarNormalCoord ρ hρ y
  have hd : 0<(r/2)^2-(r/4)^2 := by nlinarith [sq_pos_of_pos hr]
  have hp : 0<((r/2)^2-actualHaarNormalSquare ρ hρ y)/((r/2)^2-(r/4)^2) := by
    by_contra hn
    exact hy (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hn))
  have hq : ‖v‖^2 < (r/2)^2 := by
    have h := (div_pos_iff_of_pos_right hd).1 hp
    rw [actualHaarNormalSquare_eq_norm_sq] at h
    linarith
  have hn : ‖v‖≤r/2 := (sq_le_sq₀ (norm_nonneg v) (by positivity : 0≤r/2)).1 hq.le
  exact mem_closedBall_zero_iff.mpr hn

include hρ

/-- An actual invariant cutoff identically one on a whole open
zero neighborhood and supported in a genuine compact subset of
the requested original open transverse neighborhood. -/
theorem exists_actualHaarInvariantTransverseCutoff
    (V : Set Y) (hV : IsOpen V) (h0 : (0:Y)∈V) :
    ∃ (b : Y→ℝ) (O K : Set Y),
      ContDiff ℝ ∞ b ∧ IsOpen O ∧ (0:Y)∈O ∧ O⊆K ∧ IsCompact K ∧ K⊆V ∧
      tsupport b⊆K ∧ (∀ y∈O,b y=1) ∧
      (∀ (g : H)(y : Y),ρ g y∈O ↔ y∈O) ∧
      (∀ (g : H)(y : Y),b (ρ g y)=b y) := by
  let e := actualHaarNormalCoord ρ hρ
  have hv : IsOpen (e.symm ⁻¹' V) := hV.preimage e.symm.continuous
  have e0 : (0:MetricCopy (actualHaarMetric ρ hρ))∈e.symm ⁻¹' V := by simpa only [mem_preimage,map_zero] using h0
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hv 0 e0
  let O := e ⁻¹' ball 0 (r/4)
  let K := e ⁻¹' closedBall 0 (r/2)
  let b := actualHaarNormalCutoff ρ hρ r
  have hOK : O⊆K := by
    intro y hy
    change dist (e y) 0≤r/2
    change dist (e y) 0<r/4 at hy
    linarith
  have hK : IsCompact K :=
    e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hKV : K⊆V := by
    intro y hy
    have hby : e y∈ball 0 r := by
      change dist (e y) 0<r
      change dist (e y) 0≤r/2 at hy
      linarith
    have hEy : e.symm (e y)∈V := hB hby
    simpa only [e.symm_apply_apply] using hEy
  refine ⟨b,O,K,actualHaarNormalCutoff_contDiff ρ hρ r,isOpen_ball.preimage e.continuous,?_,hOK,
    hK,hKV,actualHaarNormalCutoff_support ρ hρ r hr,?_,?_,actualHaarNormalCutoff_invariant ρ hρ r⟩
  · change e 0∈ball 0 (r/4)
    rw [map_zero]
    exact mem_ball_self (by positivity)
  · intro y hy
    exact actualHaarNormalCutoff_one ρ hρ r hr y (mem_ball_zero_iff.mp hy).le
  · intro g y
    have hEq : ‖e (ρ g y)‖=‖e y‖ := by
      have hh : ‖e (ρ g y)‖^2=‖e y‖^2 := by
        simp only [e,← actualHaarNormalSquare_eq_norm_sq,actualHaarNormalSquare_invariant]
      rw [sq_eq_sq_iff_abs_eq_abs] at hh
      simpa only [abs_norm] using hh
    change e (ρ g y)∈ball 0 (r/4) ↔ e y∈ball 0 (r/4)
    simp only [mem_ball_zero_iff,hEq]

end CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
