import CannasHarness.CodexAIGCChapter30NativeCompactInvariantMetric

/-! Homework 23(5): genuine freeness off the fixed set forces the
actual signed surface weights to be units, via a nonzero point in
each local equivariant IFT chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology InnerProductSpace
open Module Set Filter Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeCartanExcision

/-- A nonzero integer power of the unit circle has trivial kernel
only when that integer is a unit. The exhibited element uses the
actual radian period of the circle, not an assumed finite weight model. -/
theorem circleZPow_kernel_trivial_isUnit (w : ℤ) (hw : w ≠ 0)
    (hfree : ∀ g : Circle, g ^ w = 1 → g = 1) : IsUnit w := by
  let t : ℝ := 2*Real.pi/(w:ℝ)
  have hwR : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  have ht : (w:ℝ)*t = 2*Real.pi := by
    dsimp [t]
    field_simp
  have hpow : Circle.exp t ^ w = 1 := by
    rw [← Circle.exp_intCast_mul,ht,Circle.exp_two_pi]
  obtain ⟨j,hj⟩ := Circle.exp_eq_one.mp (hfree _ hpow)
  have hp : (2*Real.pi:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have heq : (w:ℝ)*(j:ℝ) = 1 := by
    apply (mul_right_cancel₀ hp)
    calc
      (w:ℝ) * (j:ℝ) * (2*Real.pi) = (w:ℝ)*t := by rw [hj,mul_assoc]
      _ = 1 * (2*Real.pi) := ht.trans (one_mul _).symm
  have hInt : w*j = 1 := by exact_mod_cast heq
  exact isUnit_iff_dvd_one.mpr ⟨j,hInt.symm⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {a : NativeCircleAction E M} {p : M} {b₀ : Basis (Fin 1 × Fin 2) ℝ E}
open NativePositiveWeightedIFTChart

/-- Any actual genuine surface chart has integer weight (+1) or
(-1) if the original circle is free on the literal moving locus. -/
theorem nativeSurfaceChart_weights_signedOne
    (C : NativePositiveWeightedIFTChart a p b₀)
    (hfree : ∀ (g : Circle) (x : M), x ∈ a.movingLocus → a.act g x = x → g = 1) :
    C.weights 0 = 1 ∨ C.weights 0 = -1 := by
  have hnear : ∀ᶠ z : Model 1 in 𝓝[≠] (0:Model 1), z ∈ C.chart.target ∧ z ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (C.chart.open_target.mem_nhds C.zero_mem_target),
      self_mem_nhdsWithin] with z hz hn
    exact ⟨hz,hn⟩
  obtain ⟨z,hz,hn⟩ := hnear.exists
  let x := C.chart.symm z
  have hx : x ∈ a.movingLocus := by
    intro hf
    apply hn
    apply (blockAction_fixed_iff_zero C.weights C.nonzero_weights z).mp
    intro g
    have H := C.equivariant g x (C.chart.map_target hz)
    rw [hf g,C.chart.right_inv hz] at H
    exact H.symm
  have hker (g : Circle) (hg : g ^ (C.weights 0) = 1) : g = 1 := by
    apply hfree g x hx
    have hrot : blockRotate C.weights g z = z := by
      apply eq_of_complexCoord_eq
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [complexCoord_blockRotate]
      change ((g ^ (C.weights 0) : Circle) : ℂ) * (complexCoord 0 z) = complexCoord 0 z
      rw [hg]
      simp
    apply C.chart.injOn (C.stable_source g x (C.chart.map_target hz)) (C.chart.map_target hz)
    rw [C.equivariant g x (C.chart.map_target hz),C.chart.right_inv hz,hrot]
  have hU := circleZPow_kernel_trivial_isUnit (C.weights 0) (C.nonzero_weights 0) hker
  have H := Int.isUnit_iff_abs_eq.mp hU
  rcases (abs_eq (show (0:ℤ) ≤ 1 from by norm_num)).mp H with H|H
  · exact Or.inl H
  · exact Or.inr H

end CannasHarness.Smooth.NativeCartanExcision
