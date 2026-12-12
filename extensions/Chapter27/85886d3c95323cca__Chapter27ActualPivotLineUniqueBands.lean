import CannasHarness.Chapter27ActualIntegerPivotNativeCalibration
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000

noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27ActualIntegerLine

variable {I : Type*} [DecidableEq I]

/-- The selected nonzero pivot coordinate genuinely distinguishes
individual points of any original affine integer-projection line. -/
theorem actual_pivot_projection_and_pivot_injective (k : I → ℤ) (j : I) (hj : k j≠0)
    {x y : I → ℝ} (hP : integerPivotProjection k j y=integerPivotProjection k j x)
    (hJ : y j=x j) : y=x := by
  obtain ⟨t,ht⟩ := (integerPivotProjection_eq_iff k j hj x y).mp hP
  have htj : y j=x j+t*(k j : ℝ) := congrFun ht j
  have hjR : (k j : ℝ)≠0 := by exact_mod_cast hj
  have htz : t*(k j : ℝ)=0 := by linarith
  have hz : t=0 := (mul_eq_zero.mp htz).resolve_right hjR
  rw [ht,hz,zero_smul,add_zero]

/-- Between two attained pivot values on the exact same affine line,
the entire piece of that original line lies in every convex set
containing the endpoints. No abstract path in the image is assumed. -/
theorem actual_pivot_ordered_height_inside_convex_segment (k : I → ℤ) (j : I) (hj : k j≠0)
    {x y z : I → ℝ} (hPy : integerPivotProjection k j y=integerPivotProjection k j x)
    (hPz : integerPivotProjection k j z=integerPivotProjection k j x)
    (hxz : x j≤z j) (hzy : z j≤y j) (B : Set (I → ℝ)) (hB : Convex ℝ B)
    (hx : x∈B) (hy : y∈B) : z∈B := by
  by_cases he : x j=y j
  · have hz : z j=x j := le_antisymm (hzy.trans he.ge) hxz
    exact (actual_pivot_projection_and_pivot_injective k j hj hPz hz).symm ▸ hx
  have hyx : 0 < y j-x j := sub_pos.mpr (lt_of_le_of_ne (hxz.trans hzy) he)
  let t := (z j-x j)/(y j-x j)
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hxz) hyx.le
  have ht1 : t≤1 := (div_le_iff₀ hyx).mpr (by nlinarith)
  have hT : t*(y j-x j)=z j-x j := div_mul_cancel₀ _ (ne_of_gt hyx)
  let w := (1-t)•x+t•y
  have hw : w∈B := hB hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel _ _)
  have hwP : integerPivotProjection k j w=integerPivotProjection k j x := by
    change integerPivotProjection k j ((1-t)•x+t•y)=integerPivotProjection k j x
    rw [map_add,map_smul,map_smul,hPy,← add_smul,sub_add_cancel,one_smul]
  have hwj : w j=z j := by
    change (1-t)*x j+t*y j=z j
    linarith [hT]
  have hEq := actual_pivot_projection_and_pivot_injective k j hj (hPz.trans hwP.symm) hwj.symm
  exact hEq.symm ▸ hw

/-- Unordered endpoint version used on the actual compact sub-band. -/
theorem actual_pivot_height_between_inside_convex_segment (k : I → ℤ) (j : I) (hj : k j≠0)
    {x y z : I → ℝ} (hPy : integerPivotProjection k j y=integerPivotProjection k j x)
    (hPz : integerPivotProjection k j z=integerPivotProjection k j x)
    (hJ : z j∈Icc (min (x j) (y j)) (max (x j) (y j)))
    (B : Set (I → ℝ)) (hB : Convex ℝ B) (hx : x∈B) (hy : y∈B) : z∈B := by
  rcases le_total (x j) (y j) with h | h
  · rw [min_eq_left h,max_eq_right h] at hJ
    exact actual_pivot_ordered_height_inside_convex_segment k j hj hPy hPz hJ.1 hJ.2 B hB hx hy
  · rw [min_eq_right h,max_eq_left h] at hJ
    exact actual_pivot_ordered_height_inside_convex_segment k j hj hPy.symm (hPz.trans hPy.symm)
      hJ.1 hJ.2 B hB hy hx

#print axioms actual_pivot_projection_and_pivot_injective
#print axioms actual_pivot_ordered_height_inside_convex_segment
#print axioms actual_pivot_height_between_inside_convex_segment
end CannasHarness.Smooth.Ch27HigherRank
