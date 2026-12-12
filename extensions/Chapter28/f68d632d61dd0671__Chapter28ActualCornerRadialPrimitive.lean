import CannasHarness.Chapter28CornerRegularRadialExactness
import Mathlib.Analysis.Calculus.FDeriv.Extend
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualCornerRadialPrimitive
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28CornerRegularRadialExactness

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)

/-- Actual local convex open subset on the positive side of the corner,
whose closure stays within the given ball and with the correct upper
bounds. Its closure contains the original relative corner near q. -/
theorem actualCorner_small_regular_tube (R e : ℝ) (hR : 0<R) (c q : V)
    (hq : q∈Metric.ball c e∩finiteHalfMomentCorner R) :
    ∃ δ : ℝ,0<δ ∧
      closure (Metric.ball q δ∩(Metric.ball c e∩finitePositiveMomentCorner R))⊆
        Metric.ball c e∩finiteHalfMomentCorner R ∧
      Metric.ball q δ∩(Metric.ball c e∩finiteHalfMomentCorner R)⊆
        closure (Metric.ball q δ∩(Metric.ball c e∩finitePositiveMomentCorner R)) := by
  let upper : Set V := Set.pi univ (fun _ : ι↦Iio R)
  let nonneg : Set V := Set.pi univ (fun _ : ι↦Ici (0:ℝ))
  let O := Metric.ball c e∩upper
  have hO : IsOpen O := isOpen_ball.inter (isOpen_set_pi finite_univ fun _ _↦isOpen_Iio)
  have hqO : q∈O := ⟨hq.1,fun i hi↦(hq.2 i hi).2⟩
  obtain ⟨a,ha,hB⟩ := Metric.isOpen_iff.mp hO q hqO
  have hδ : 0<a/2 := by linarith
  let B := Metric.ball q (a/2)
  let S := Metric.ball c e∩finitePositiveMomentCorner R
  let D := Metric.ball c e∩finiteHalfMomentCorner R
  have hBO : closure B⊆O :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      ((closedBall_subset_ball (by linarith)).trans hB)
  have hSnonneg : S⊆nonneg := fun _ hx i hi↦(hx.2 i hi).1.le
  have hNonneg : IsClosed nonneg := isClosed_set_pi fun _ _↦isClosed_Ici
  have hC : closure (B∩S)⊆D := by
    intro p hp
    have hupper := hBO (closure_mono inter_subset_left hp)
    have hlow := closure_minimal (inter_subset_right.trans hSnonneg) hNonneg hp
    exact ⟨hupper.1,fun i hi↦⟨hlow i hi,hupper.2 i hi⟩⟩
  have hDensity := finiteHalfMomentCorner_relBall_subset_closure_positive R hR c e
  have hD : B∩D⊆closure (B∩S) := fun _ hp↦isOpen_ball.inter_closure ⟨hp.1,hDensity hp.2⟩
  exact ⟨a/2,hδ,hC,hD⟩

/-- The *actual* straight-line scalar primitive on the true half-sided
moment corner, with all-order within smoothness and true derivative
equal to the original phase one-form. Symmetry is required for the
actual within derivative on the same D, not a preselected extension. -/
theorem actualCornerRadialPrimitive_exists
    (τ : V→V) (c : V) (e R : ℝ) (he : 0<e) (hR : 0<R)
    (hc : c∈finiteHalfMomentCorner R)
    (hτ : ContDiffOn ℝ ∞ τ (Metric.ball c e∩finiteHalfMomentCorner R))
    (hClosed : ∀q∈Metric.ball c e∩finiteHalfMomentCorner R,∀u v : V,
      cornerDot v (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q u)=
        cornerDot u (fderivWithin ℝ τ (Metric.ball c e∩finiteHalfMomentCorner R) q v)) :
    ∃ a : V,a∈Metric.ball c e∩finitePositiveMomentCorner R ∧
      ContDiffOn ℝ ∞ (cornerRadialPotential τ a) (Metric.ball c e∩finiteHalfMomentCorner R) ∧
      cornerRadialPotential τ a a=0 ∧
      ∀q∈Metric.ball c e∩finiteHalfMomentCorner R,
        HasFDerivWithinAt (cornerRadialPotential τ a) (cornerCovector (τ q))
          (Metric.ball c e∩finiteHalfMomentCorner R) q := by
  let D := Metric.ball c e∩finiteHalfMomentCorner R
  let S := Metric.ball c e∩finitePositiveMomentCorner R
  have hS : IsOpen S := isOpen_ball.inter (finitePositiveMomentCorner_isOpen _)
  have hSD : S⊆D := inter_subset_inter_right _ (finitePositiveMomentCorner_subset_half R)
  have hDense : D⊆closure S := finiteHalfMomentCorner_relBall_subset_closure_positive R hR c e
  have hConvD : Convex ℝ D :=
    (convex_ball _ _).inter (convex_pi fun _ _↦convex_Ico _ _)
  have hConvS : Convex ℝ S :=
    (convex_ball _ _).inter (convex_pi fun _ _↦convex_Ioo _ _)
  have hUnique : UniqueDiffOn ℝ D := by
    change UniqueDiffOn ℝ (Metric.ball c e∩finiteHalfMomentCorner R)
    rw [inter_comm]
    exact (finiteHalfMomentCorner_uniqueDiff R hR).inter isOpen_ball
  obtain ⟨a,ha⟩ := closure_nonempty_iff.mp ⟨c,hDense ⟨mem_ball_self he,hc⟩⟩
  let P := cornerRadialPotential τ a
  have hPc : ContinuousOn P D := cornerRadialPotential_continuousOn τ D hConvD hτ.continuousOn a (hSD ha)
  have hK := (cornerCovector (ι:=ι)).contDiff.comp_contDiffOn hτ
  change ContDiffOn ℝ ∞ (fun q : V ↦ cornerCovector (τ q)) D at hK
  have hSsym (q : V) (hq : q∈S) (u v : V) :
      cornerDot v (fderiv ℝ τ q u)=cornerDot u (fderiv ℝ τ q v) := by
    have hh := hClosed q (hSD hq) u v
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hS.mem_nhds hq) hSD)] at hh
    exact hh
  have hDeriv (q : V) (hq : q∈S) : HasFDerivAt P (cornerCovector (τ q)) q :=
    cornerRadialPotential_hasFDerivAt_regular τ S hS hConvS (hτ.mono hSD) a q ha hq hSsym
  have hWithin (q : V) (hq : q∈D) : HasFDerivWithinAt P (cornerCovector (τ q)) D q := by
    obtain ⟨δ,hδ,hCD,hDδ⟩ := actualCorner_small_regular_tube R e hR c q hq
    let U := Metric.ball q δ∩S
    have hUC : Convex ℝ U := (convex_ball _ _).inter hConvS
    have hU : IsOpen U := isOpen_ball.inter hS
    have hdiff : DifferentiableOn ℝ P U := fun y hy↦(hDeriv y hy.2).differentiableAt.differentiableWithinAt
    have hC (y : V) (hy : y∈closure U) : ContinuousWithinAt P U y :=
      (hPc y (hCD hy)).mono (subset_closure.trans hCD)
    have hL : (fun y : V↦fderiv ℝ P y)=ᶠ[𝓝[U] q] (fun y↦cornerCovector (τ y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hDeriv y hy.2).fderiv
    have hlim : Tendsto (fun y : V↦fderiv ℝ P y) (𝓝[U] q) (𝓝 (cornerCovector (τ q))) :=
      ((hK.continuousOn q hq).mono (subset_closure.trans hCD)).congr' hL.symm
    apply (hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hUC hU hC hlim).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds q hδ))
      self_mem_nhdsWithin) hDδ
  have hSmooth : ContDiffOn ℝ ∞ P D := by
    apply (contDiffOn_infty_iff_fderivWithin hUnique).mpr
    refine ⟨fun q hq↦(hWithin q hq).differentiableWithinAt,?_⟩
    exact hK.congr (fun q hq↦(hWithin q hq).fderivWithin (hUnique q hq))
  refine ⟨a,ha,hSmooth,?_,hWithin⟩
  unfold cornerRadialPotential cornerRadialIntegrand
  simp only [sub_self,map_zero,intervalIntegral.integral_zero]
end CannasHarness.Chapter28ActualCornerRadialPrimitive
