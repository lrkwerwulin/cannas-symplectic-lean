import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Algebra.Group.Units.Equiv

/-! The model disk is an actual sublevel of a positive-definite
symmetric bilinear form obtained by averaging a Euclidean metric. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {H V W : Type*} [Group H] [Fintype H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Use any continuous linear Euclidean coordinates and average the
pulled-back inner product under every actual representation element. -/
def finiteAveragedInner (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (Fintype.card H : ℝ)⁻¹ • ∑ h : H,
    let L := e.toLinearEquiv.toLinearMap.comp (A h).toLinearMap
    ((innerₗ W).comp L).compl₂ L

omit [Group H] in
theorem finiteAveragedInner_apply (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W) (v w : V) :
    finiteAveragedInner A e v w =
      (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ⟪e (A h v), e (A h w)⟫ := by
  simp [finiteAveragedInner,LinearMap.sum_apply,smul_eq_mul]

omit [Group H] in
theorem finiteAveragedInner_symm (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W) (v w : V) :
    finiteAveragedInner A e v w = finiteAveragedInner A e w v := by
  rw [finiteAveragedInner_apply,finiteAveragedInner_apply]
  simp only [real_inner_comm]

theorem finiteAveragedInner_invariant (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W)
    (hA : ∀ g h v, A (g*h) v = A g (A h v)) (g : H) (v w : V) :
    finiteAveragedInner A e (A g v) (A g w) = finiteAveragedInner A e v w := by
  rw [finiteAveragedInner_apply,finiteAveragedInner_apply]
  simp only [← hA]
  exact congrArg ((Fintype.card H : ℝ)⁻¹ * ·)
    (Equiv.sum_comp (Equiv.mulRight g) (fun h ↦ ⟪e (A h v), e (A h w)⟫))

omit [Group H] in
theorem finiteAveragedInner_self (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W) (v : V) :
    finiteAveragedInner A e v v =
      (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ‖e (A h v)‖ ^ 2 := by
  rw [finiteAveragedInner_apply]
  simp only [real_inner_self_eq_norm_sq]

omit [Group H] in
theorem continuous_finiteAveragedInner_self (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W) :
    Continuous (fun v : V ↦ finiteAveragedInner A e v v) := by
  simp only [finiteAveragedInner_self]
  exact continuous_const.mul (continuous_finsetSum _ fun h _ ↦
    ((e.continuous.comp (A h).continuous).norm).pow 2)

theorem finiteAveragedInner_bound (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W)
    (hA : ∀ v, A 1 v = v) (v : V) :
    (Fintype.card H : ℝ)⁻¹ * ‖e v‖ ^ 2 ≤ finiteAveragedInner A e v v := by
  rw [finiteAveragedInner_self]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hx : ‖e (A 1 v)‖ ^ 2 ≤ ∑ h : H, ‖e (A h v)‖ ^ 2 :=
    Finset.single_le_sum (f := fun h : H ↦ ‖e (A h v)‖ ^ 2) (fun h _ ↦ sq_nonneg _) (Finset.mem_univ (1 : H))
  rwa [hA] at hx

theorem finiteAveragedInner_pos (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W)
    (hA : ∀ v, A 1 v = v) {v : V} (hv : v ≠ 0) :
    0 < finiteAveragedInner A e v v := by
  have he : e v ≠ 0 := (map_ne_zero_iff e e.injective).mpr hv
  exact lt_of_lt_of_le (mul_pos (by
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he))) (finiteAveragedInner_bound A e hA v)

/-- A positive-definite ellipsoidal open disk of arbitrarily small size
exists inside every neighborhood of the true zero vector. The quadratic
form is the fixed averaged inner product, not an abstract disk object. -/
theorem exists_finiteAveragedDisk
    (A : H → V →L[ℝ] V) (e : V ≃L[ℝ] W)
    (h₁ : ∀ v, A 1 v = v) (hA : ∀ g h v, A (g*h) v = A g (A h v))
    (U : Set V) (hU : U ∈ 𝓝 (0 : V)) :
    ∃ δ : ℝ, 0 < δ ∧
      let B : Set V := {v | finiteAveragedInner A e v v < δ}
      IsOpen B ∧ 0 ∈ B ∧ B ⊆ U ∧ ∀ g, MapsTo (A g) B B := by
  have hImg : e '' U ∈ Filter.map e (𝓝 (0 : V)) := by
    change e ⁻¹' (e '' U) ∈ 𝓝 (0 : V)
    exact Filter.mem_of_superset hU (fun x hx ↦ ⟨x,hx,rfl⟩)
  have ht : Filter.map e (𝓝 (0 : V)) = 𝓝 (e (0 : V)) := e.toHomeomorph.map_nhds_eq _
  rw [ht] at hImg
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hImg
  let c := (Fintype.card H : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let δ := c * r ^ 2
  have hδ : 0 < δ := mul_pos hc (sq_pos_of_pos hr)
  refine ⟨δ,hδ,isOpen_lt (continuous_finiteAveragedInner_self A e) continuous_const,?_,?_,?_⟩
  · change finiteAveragedInner A e 0 0 < δ
    simpa only [map_zero,LinearMap.zero_apply] using hδ
  · intro v hv
    have hb : c * ‖e v‖ ^ 2 < c * r ^ 2 :=
      lt_of_le_of_lt (finiteAveragedInner_bound A e h₁ v) hv
    have hs : ‖e v‖ ^ 2 < r ^ 2 := lt_of_mul_lt_mul_left hb hc.le
    have hh : ‖e v‖ < r := by
      by_contra! h
      have hle : r ^ 2 ≤ ‖e v‖ ^ 2 := by
        have hp : 0 ≤ (‖e v‖ - r) * (‖e v‖ + r) :=
          mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg _) hr.le)
        nlinarith
      exact (not_le_of_gt hs) hle
    have hball : e v ∈ Metric.ball (e (0 : V)) r := by
      simpa only [Metric.mem_ball,map_zero,dist_zero_right] using hh
    obtain ⟨w,hw,hwv⟩ := hrU hball
    exact (e.injective hwv) ▸ hw
  · intro g v hv
    change finiteAveragedInner A e (A g v) (A g v) < δ
    rw [finiteAveragedInner_invariant A e hA]
    exact hv

end CannasHarness.Smooth.Ch24FiniteSlice
