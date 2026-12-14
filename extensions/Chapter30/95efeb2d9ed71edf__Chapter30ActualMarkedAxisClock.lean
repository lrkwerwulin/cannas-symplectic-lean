import CannasHarness.Chapter30ActualPhysicalFixedCouplingRestriction

/-! The actual nonzero axial clock of a finite marked physical
band, and the linear identity used to read its curvature coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section MarkedAxis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℝ}

/-- This is a member of the very same open physical clock ball,
with exactly one coordinate equal to the requested signed size. -/
def bookActualMarkedAxisClock (a : ℝ) (ha : |a| < r) (i : ι) :
    ↥(bookActualClockOpens (BookActualClockCoordinates ι) r) :=
  ⟨Pi.single i a, by
    change dist (Pi.single i a : BookActualClockCoordinates ι) 0 < r
    rwa [dist_zero_right,Pi.norm_single,Real.norm_eq_abs]⟩

theorem book_actual_marked_axis_clock_val (a : ℝ) (ha : |a| < r) (i : ι) :
    (bookActualMarkedAxisClock a ha i : BookActualClockCoordinates ι) = Pi.single i a :=
  rfl

theorem book_actual_marked_axis_clock_at (a : ℝ) (ha : |a| < r) (i : ι) :
    (bookActualMarkedAxisClock a ha i : BookActualClockCoordinates ι) i = a := by
  change (Pi.single i a : ι → ℝ) i = a
  simp only [Pi.single_eq_same]

theorem book_actual_marked_axis_clock_off (a : ℝ) (ha : |a| < r) {i j : ι}
    (hji : j ≠ i) :
    (bookActualMarkedAxisClock a ha i : BookActualClockCoordinates ι) j = 0 := by
  change (Pi.single i a : ι → ℝ) j = 0
  simp only [Pi.single_eq_of_ne hji]

theorem book_actual_marked_axis_clock_nonzero {a : ℝ} (ha : |a| < r)
    (ha₀ : a ≠ 0) (i : ι) :
    (bookActualMarkedAxisClock a ha i : BookActualClockCoordinates ι) ≠ 0 := by
  intro h
  have hi := congrFun h i
  rw [book_actual_marked_axis_clock_at] at hi
  exact ha₀ hi

/-- The actual radius supplies a nonzero size on every axis; no
extra bound beyond the given physical band is needed. -/
theorem book_actual_half_radius_axis_size (hr : 0 < r) :
    (r/2) ≠ 0 ∧ |r/2| < r := by
  have hp : 0 < r/2 := half_pos hr
  exact ⟨hp.ne',by simpa only [abs_of_pos hp] using half_lt_self hr⟩

/-- At the actual axis the signed curvature sum picks out exactly
its one geometric coefficient, not a linearization in the clock. -/
theorem book_actual_marked_axis_weighted_sum {W : Type*}
    [AddCommMonoid W] [Module ℝ W]
    (a : ℝ) (ha : |a| < r) (i : ι) (B : ι → W) :
    (∑ j, (bookActualMarkedAxisClock a ha i : BookActualClockCoordinates ι) j • B j) =
      a • B i := by
  rw [Finset.sum_eq_single i]
  · rw [book_actual_marked_axis_clock_at]
  · intro j _ hji
    rw [book_actual_marked_axis_clock_off a ha hji,zero_smul]
  · simp

end MarkedAxis

section Pullback
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]

/-- Tensor pullback respects the specific scaled difference used
for extraction, for the true native derivative of the stated map. -/
theorem book_native_two_pullback_scaled_difference (f : X → Y)
    (s : ℝ) (B C : BookNativeTwoForm F Y) :
    bookNativeTwoPullback (E:=E) (F:=F) f (s • (B - C)) =
      s • (bookNativeTwoPullback (E:=E) (F:=F) f B -
        bookNativeTwoPullback (E:=E) (F:=F) f C) := by
  funext x
  ext v
  rfl

/-- Recover the coefficient with the original negative coupling
sign, from an exact identity at *any* nonzero signed sample. -/
theorem book_axis_extract_signed_coefficient {W : Type*} [AddCommGroup W] [Module ℝ W]
    {a : ℝ} (ha : a ≠ 0) (B C K : W) (h : C = B - a • K) :
    a⁻¹ • (B - C) = K := by
  rw [h,sub_sub_cancel,smul_smul,inv_mul_cancel₀ ha,one_smul]

end Pullback
end Cannas.ActualBookNearbyFree
