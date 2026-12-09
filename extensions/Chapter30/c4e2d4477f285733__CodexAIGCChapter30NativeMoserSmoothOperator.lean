import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening

/-! Smooth superposition in the actual uniform norm on continuous paths.
This operator is used by the fixed-interval Picard equation for smooth
dependence, not a smoothness assumption on its solutions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Topology
open Set Filter Asymptotics

namespace CannasHarness.Smooth.Ch30NativeMoser

universe u v
variable {K : Type v} [TopologicalSpace K]

/-- Genuine superposition: postcompose each continuous path by a fixed
continuous map. All path spaces use the standard Mathlib topology. -/
def nativePathSuperposition {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E,F)) (φ : C(K,E)) : C(K,F) := f.comp φ

@[simp] theorem nativePathSuperposition_apply {E F : Type u} [TopologicalSpace E]
    [TopologicalSpace F] (f : C(E,F)) (φ : C(K,E)) (z : K) :
    nativePathSuperposition f φ z = f (φ z) := rfl

section Normed

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompactSpace K]

private def pointwiseNativeCLMApply (D : C(K,E →L[ℝ] F)) (h : C(K,E)) : C(K,F) :=
  ⟨fun z => D z (h z),D.continuous.clm_apply h.continuous⟩

/-- Pointwise application is a single bounded operator into operator space,
with its actual sup norm estimate. -/
def nativePathPointwiseCLM :
    C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let L : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) :=
    LinearMap.mk₂ ℝ pointwiseNativeCLMApply
      (by intro D₁ D₂ h; ext z; rfl)
      (by intro r D h; ext z; rfl)
      (by intro D h₁ h₂; ext z; exact (D z).map_add _ _)
      (by intro r D h; ext z; exact (D z).map_smul _ _)
  refine LinearMap.mkContinuous₂ (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L 1 ?_
  intro D h
  rw [one_mul]
  apply (ContinuousMap.norm_le ((L D) h) (mul_nonneg (norm_nonneg D) (norm_nonneg h))).2
  intro z
  change ‖D z (h z)‖ ≤ ‖D‖ * ‖h‖
  exact ((D z).le_opNorm (h z)).trans <|
    mul_le_mul (D.norm_coe_le_norm z) (h.norm_coe_le_norm z) (norm_nonneg (h z)) (norm_nonneg D)

@[simp] theorem nativePathPointwiseCLM_apply
    (D : C(K,E →L[ℝ] F)) (h : C(K,E)) (z : K) :
    nativePathPointwiseCLM D h z = D z (h z) := rfl

/-- Exact pointwise remainder bound, with the same derivative error
constant on the entire ball. -/
private theorem pathPointRemainder (f : C(E,F)) (D : C(E,E →L[ℝ] F))
    (hD : ∀ y, HasFDerivAt f (D y) y) {x a : E} {δ η : ℝ} (hδ : 0 < δ)
    (ha : ‖a‖ < δ) (hclose : ∀ y ∈ Metric.ball x δ, ‖D y - D x‖ ≤ η) :
    ‖f (x+a) - f x - D x a‖ ≤ η * ‖a‖ := by
  let g : E → F := fun y => f y - D x y
  have hG (y : E) (hy : y ∈ Metric.ball x δ) :
      HasFDerivWithinAt g (D y-D x) (Metric.ball x δ) y :=
    ((hD y).sub (D x).hasFDerivAt).hasFDerivWithinAt
  have hxa : x+a ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact ha
  have h := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hG hclose
    (Metric.mem_ball_self hδ) hxa
  rw [add_sub_cancel_left] at h
  have he : g (x+a)-g x = f (x+a) - f x - D x a := by
    simp only [g,map_add]; abel
  rwa [he] at h

variable [ProperSpace E]

/-- The actual Fréchet derivative of the Nemytskii operator on the
continuous-map norm. A compact buffer around the image of the nominal
path gives uniform derivative control by compactness, not merely
separate pointwise differentiability. -/
theorem nativePathSuperposition_hasFDerivAt
    (f : C(E,F)) (D : C(E,E →L[ℝ] F)) (hD : ∀ y, HasFDerivAt f (D y) y)
    (φ : C(K,E)) :
    HasFDerivAt (nativePathSuperposition (K := K) f)
      (nativePathPointwiseCLM (nativePathSuperposition D φ)) φ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro η hη
  let C₁ := Metric.cthickening 1 (Set.range φ)
  have hC₁ : IsCompact C₁ := (isCompact_range φ.continuous).cthickening
  obtain ⟨δ,hδ,hδu⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hC₁.uniformContinuousOn_of_continuous D.continuous.continuousOn) η hη
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  filter_upwards [Metric.ball_mem_nhds (0 : C(K,E)) hr] with h hh
  have hh' : ‖h‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hη.le (norm_nonneg _))).2
  intro z
  simp only [ContinuousMap.sub_apply, nativePathSuperposition_apply, ContinuousMap.add_apply,
    nativePathPointwiseCLM_apply]
  have hf : ‖h z‖ < r := (h.norm_coe_le_norm z).trans_lt hh'
  have hb : ∀ y ∈ Metric.ball (φ z) r, ‖D y - D (φ z)‖ ≤ η := by
    intro y hy
    have hzr : φ z ∈ Set.range φ := ⟨z,rfl⟩
    have hzc : φ z ∈ C₁ := Metric.self_subset_cthickening (Set.range φ) hzr
    have hy' := Metric.mem_ball.mp hy
    have hyc : y ∈ C₁ := Metric.mem_cthickening_of_dist_le y (φ z) 1
      (Set.range φ) hzr ((hy'.trans_le (min_le_right _ _)).le)
    have h := hδu y hyc (φ z) hzc (hy'.trans_le (min_le_left _ _))
    simpa only [dist_eq_norm] using h.le
  exact (pathPointRemainder f D hD hr hf hb).trans
    (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm z) hη.le)

/-- The actual superposition operator inherits every finite smoothness
order. Its derivative is the same superposition applied to the
derivative-valued map, followed by the verified bounded pointwise
application. -/
theorem nativePathSuperposition_contDiff_nat (n : ℕ)
    (f : C(E,F)) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (nativePathSuperposition (K := K) f) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact ContinuousMap.continuous_postcomp f
  | succ n ih =>
    have hn : (↑(n+1) : ℕ∞ω) = (↑n : ℕ∞ω) + 1 := by exact_mod_cast rfl
    rw [hn,contDiff_succ_iff_fderiv] at hf ⊢
    obtain ⟨hFd,_,hF'⟩ := hf
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hF'.continuous⟩
    have hd : ∀ φ : C(K,E), HasFDerivAt (nativePathSuperposition (K := K) f)
        (nativePathPointwiseCLM (nativePathSuperposition D φ)) φ :=
      fun φ => nativePathSuperposition_hasFDerivAt f D (fun y => (hFd y).hasFDerivAt) φ
    refine ⟨fun φ => (hd φ).differentiableAt,by simp,?_⟩
    have hd' : (fderiv ℝ (nativePathSuperposition (K := K) f)) =
        (fun φ => nativePathPointwiseCLM (nativePathSuperposition D φ)) := funext
      (fun φ => (hd φ).fderiv)
    rw [hd']
    have hcomp := ih D hF'
    let L : C(K,E →L[ℝ] F) →L[ℝ] (C(K,E) →L[ℝ] C(K,F)) := nativePathPointwiseCLM
    have hL : ContDiff ℝ n L := ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := C(K,E →L[ℝ] F)) (F := C(K,E) →L[ℝ] C(K,F)) (n := (n : ℕ∞ω)) L
    exact hL.comp hcomp

/-- Genuine smoothness of superposition on the uniform norm path space. -/
theorem nativePathSuperposition_contDiff
    (f : C(E,F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (nativePathSuperposition (K := K) f) :=
  contDiff_infty.mpr (fun n => nativePathSuperposition_contDiff_nat n f (contDiff_infty.mp hf n))

end Normed
end CannasHarness.Smooth.Ch30NativeMoser
