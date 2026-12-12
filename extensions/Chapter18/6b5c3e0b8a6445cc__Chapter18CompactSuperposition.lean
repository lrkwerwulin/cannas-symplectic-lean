import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Actual smooth nonlinear superposition on compact paths

This is a new proof, not a recovered historical module. Compactness
is used only for the finite-dimensional model-space ball and for the
uniform norm on continuous paths, never for a ball in path space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch18CompactSuperposition

universe u w
variable {K : Type w} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual variable-operator action on continuous paths. -/
def applyPath (a : C(K, E →L[ℝ] F)) (v : C(K, E)) : C(K, F) :=
  ⟨fun t => a t (v t), a.continuous.clm_apply v.continuous⟩

theorem norm_applyPath_le (a : C(K, E →L[ℝ] F)) (v : C(K, E)) :
    ‖applyPath a v‖ ≤ ‖a‖ * ‖v‖ := by
  apply ((applyPath a v).norm_le (mul_nonneg (norm_nonneg a) (norm_nonneg v))).mpr
  intro t
  change ‖a t (v t)‖ ≤ ‖a‖ * ‖v‖
  exact (a t).le_opNorm _ |>.trans
    (mul_le_mul (a.norm_coe_le_norm t) (v.norm_coe_le_norm t)
      (norm_nonneg (v t)) (norm_nonneg a))

def applyPathL (a : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := applyPath a
      map_add' := by intro v z; ext t; exact map_add (a t) (v t) (z t)
      map_smul' := by intro c v; ext t; exact map_smul (a t) c (v t) }
    ‖a‖ (fun v => norm_applyPath_le a v)

theorem norm_applyPathL_le (a : C(K, E →L[ℝ] F)) : ‖applyPathL a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  exact norm_applyPath_le a

/-- The derivative-assembly map is itself a genuine bounded linear map. -/
def operatorPathL : C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  LinearMap.mkContinuous
    { toFun := fun a : C(K, E →L[ℝ] F) => applyPathL a
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        change (a t + b t) (v t) = a t (v t) + b t (v t)
        rfl
      map_smul' := by
        intro c a
        apply ContinuousLinearMap.ext
        intro v
        apply ContinuousMap.ext
        intro t
        change (c • a t) (v t) = c • a t (v t)
        rfl }
    1 (fun a => by
      change ‖applyPathL a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact norm_applyPathL_le a)

/-- Actual postcomposition, with no chosen replacement path. -/
def superpose (f : E → F) (hf : Continuous f) (u : C(K, E)) : C(K, F) :=
  ⟨fun t => f (u t), hf.comp u.continuous⟩

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem superpose_continuous (f : E → F) (hf : Continuous f) :
    Continuous (superpose (K := K) f hf) :=
  ContinuousMap.continuous_postcomp ⟨f, hf⟩

variable [FiniteDimensional ℝ E]

/-- Uniform Fréchet remainder control on every bounded set, obtained
from compactness of a larger finite-dimensional ball. -/
theorem exists_uniform_remainder_bound (f : E → F) (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (_hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ y : E, ‖y‖ ≤ R → ∀ z : E, ‖z - y‖ < δ →
      ‖f z - f y - fderiv ℝ f y (z - y)‖ ≤ ε * ‖z - y‖ := by
  let A := closedBall (0 : E) (R + 1)
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv one_ne_zero
  have hUC : UniformContinuousOn (fderiv ℝ f) A :=
    (isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous hDf.continuousOn
  obtain ⟨η, hη, hcontrol⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  let δ := min η 1
  have hδ : 0 < δ := lt_min hη zero_lt_one
  have hδη : δ ≤ η := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro y hy z hz
  have hyA : y ∈ A := by change dist y 0 ≤ R + 1; rw [dist_zero_right]; linarith
  have hball (v : E) (hv : v ∈ ball y δ) : v ∈ A := by
    have hd : ‖v - y‖ < δ := dist_eq_norm v y ▸ hv
    change dist v 0 ≤ R + 1
    rw [dist_zero_right]
    have hn := norm_add_le (v - y) y
    rw [sub_add_cancel] at hn
    linarith
  have hbound (v : E) (hv : v ∈ ball y δ) :
      ‖fderiv ℝ f v - fderiv ℝ f y‖ ≤ ε := by
    have hh := hcontrol v (hball v hv) y hyA
      (lt_of_lt_of_le hv hδη)
    rw [dist_eq_norm] at hh
    exact hh.le
  have hd (v : E) (_ : v ∈ ball y δ) :
      HasFDerivWithinAt (fun a : E => f a - fderiv ℝ f y a)
        (fderiv ℝ f v - fderiv ℝ f y) (ball y δ) v :=
    ((hf.differentiable (by simp) v).hasFDerivAt.sub
      (fderiv ℝ f y).hasFDerivAt).hasFDerivWithinAt
  have hM := (convex_ball y δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hd hbound (mem_ball_self hδ) (show z ∈ ball y δ from by rwa [mem_ball, dist_eq_norm])
  have he : (f z - fderiv ℝ f y z) - (f y - fderiv ℝ f y y) =
      f z - f y - fderiv ℝ f y (z - y) := by rw [map_sub]; abel
  rwa [he] at hM

/-- The actual pointwise derivative path, assembled into a bounded
operator on uniform-norm path space. -/
def superposeDeriv (f : E → F) (hf : ContDiff ℝ ∞ f) (u : C(K, E)) :
    C(K, E) →L[ℝ] C(K, F) :=
  applyPathL (superpose (fderiv ℝ f)
    ((hf.of_le (by simp) : ContDiff ℝ 1 f).continuous_fderiv one_ne_zero) u)

/-- This is a Fréchet derivative in the uniform Banach norm, not
merely pointwise differentiation of each evaluated path. -/
theorem superpose_hasFDerivAt (f : E → F) (hf : ContDiff ℝ ∞ f) (u : C(K, E)) :
    HasFDerivAt (superpose f hf.continuous) (superposeDeriv f hf u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨δ, hδ, _, hb⟩ := exists_uniform_remainder_bound f hf ‖u‖ (norm_nonneg u) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with h hh
  have hnorm : ‖h‖ < δ := by simpa only [mem_ball, dist_zero_right] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro t
  change ‖f (u t + h t) - f (u t) - fderiv ℝ f (u t) (h t)‖ ≤ ε * ‖h‖
  have hsmall : ‖u t + h t - u t‖ < δ := by
    simpa only [add_sub_cancel_left] using (h.norm_coe_le_norm t).trans_lt hnorm
  have hr := hb (u t) (u.norm_coe_le_norm t) (u t + h t) hsmall
  simp only [add_sub_cancel_left] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)

/-- Finite-order smoothness is obtained from the actual derivative
formula by induction, including all operator-valued derivative targets. -/
theorem superpose_contDiff_nat (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : E → G) (hf : ContDiff ℝ ∞ f),
      ContDiff ℝ n (superpose (K := K) f hf.continuous) := by
  induction n with
  | zero =>
    intro G _ _ f hf
    exact contDiff_zero.mpr (superpose_continuous f hf.continuous)
  | succ n ih =>
    intro G _ _ f hf
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun u => (superpose_hasFDerivAt f hf u).differentiableAt, by simp, ?_⟩
    have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have he : fderiv ℝ (superpose (K := K) f hf.continuous) =
        operatorPathL ∘ superpose (fderiv ℝ f) hDf.continuous := by
      funext u
      exact (superpose_hasFDerivAt f hf u).fderiv
    rw [he]
    exact (operatorPathL (K := K) (E := E) (F := G)).contDiff.comp
      (ih (fderiv ℝ f) hDf)

/-- Genuine C∞ nonlinear superposition on compact uniform-norm paths. -/
theorem superpose_contDiff (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (superpose (K := K) f hf.continuous) := by
  apply contDiff_infty.mpr
  intro n
  exact superpose_contDiff_nat n f hf

end CannasHarness.Smooth.Ch18CompactSuperposition
