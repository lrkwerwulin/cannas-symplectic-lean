import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch27ActualIntegerLine

/-- The actual target index set obtained by deleting the nonzero pivot. -/
abbrev OffPivot {I : Type*} (j : I) := {i : I // i ≠ j}

/-- The given integer vector in the native real coordinate space. -/
def integerRealDirection {I : Type*} (k : I → ℤ) : I → ℝ :=
  fun i => k i

section Pivot
variable {I : Type*} [DecidableEq I]

/-- Columns k_j e_i − k_i e_j in the convention A : I × (I minus j).
The actual smooth subgroup parameter map is defined on these integer columns. -/
def integerPivotColumn (k : I → ℤ) (j r : I) (i : OffPivot j) : ℤ :=
  (if r = i.1 then k j else 0) - (if r = j then k i.1 else 0)

/-- The actual transpose projection along the given integer direction,
written on the literal original coordinate space. -/
def integerPivotProjection (k : I → ℤ) (j : I) :
    (I → ℝ) →L[ℝ] (OffPivot j → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (k j : ℝ) • (ContinuousLinearMap.proj i.1 : (I → ℝ) →L[ℝ] ℝ) -
      (k i.1 : ℝ) • ContinuousLinearMap.proj j

omit [DecidableEq I] in
@[simp] theorem integerPivotProjection_apply (k : I → ℤ) (j : I)
    (x : I → ℝ) (i : OffPivot j) :
    integerPivotProjection k j x i = (k j : ℝ)*x i.1 - (k i.1 : ℝ)*x j := rfl

/-- Actual continuous section setting the pivot coordinate equal to zero
and dividing all off-pivot coordinates by the nonzero pivot entry. -/
def integerPivotSection (k : I → ℤ) (j : I) :
    (OffPivot j → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if hi : i = j then 0 else (k j : ℝ)⁻¹ • ContinuousLinearMap.proj ⟨i,hi⟩

@[simp] theorem integerPivotSection_pivot (k : I → ℤ) (j : I) (x : OffPivot j → ℝ) :
    integerPivotSection k j x j = 0 := by
  simp [integerPivotSection]

@[simp] theorem integerPivotSection_off (k : I → ℤ) (j : I)
    (x : OffPivot j → ℝ) (i : OffPivot j) :
    integerPivotSection k j x i.1 = (k j : ℝ)⁻¹*x i := by
  simp [integerPivotSection, i.property, smul_eq_mul]

theorem integerPivotProjection_section (k : I → ℤ) (j : I) (hj : k j ≠ 0)
    (q : OffPivot j → ℝ) : integerPivotProjection k j (integerPivotSection k j q) = q := by
  have hr : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
  funext i
  rw [integerPivotProjection_apply,integerPivotSection_off,integerPivotSection_pivot,mul_zero,
      sub_zero,← mul_assoc,mul_inv_cancel₀ hr,one_mul]

/-- This is a true surjective open projection, by its constructed
continuous right inverse, not a rank witness or an open-map assumption. -/
theorem integerPivotProjection_surjective_open (k : I → ℤ) (j : I) (hj : k j ≠ 0) :
    Surjective (integerPivotProjection k j) ∧ IsOpenMap (integerPivotProjection k j) := by
  refine ⟨fun y => ⟨integerPivotSection k j y,integerPivotProjection_section k j hj y⟩,?_⟩
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  let P := integerPivotProjection k j
  let R := integerPivotSection k j
  let T (y : OffPivot j → ℝ) := x+R (y-P x)
  have hT : Continuous T := continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  have hx' : T (P x) ∈ U := by simpa [T] using hx
  refine Filter.mem_of_superset ((hU.preimage hT).mem_nhds hx') ?_
  intro y hy
  refine ⟨T y,hy,?_⟩
  change P (x+R (y-P x)) = y
  rw [map_add,integerPivotProjection_section k j hj]
  abel

/-- Genuine kernel equality (both directions), with no primitivity
assumption on k. The exact REAL kernel line is unchanged by an integral
multiple; the integer torus map itself need not be injective. -/
theorem integerPivotProjection_eq_zero_iff (k : I → ℤ) (j : I) (hj : k j ≠ 0)
    (z : I → ℝ) :
    integerPivotProjection k j z = 0 ↔ ∃ t : ℝ, z = t • integerRealDirection k := by
  have hr : (k j : ℝ) ≠ 0 := by exact_mod_cast hj
  constructor
  · intro h
    refine ⟨z j/(k j : ℝ),?_⟩
    funext i
    change z i = (z j/(k j : ℝ))*(k i : ℝ)
    by_cases hi : i = j
    · subst i
      exact (div_mul_cancel₀ _ hr).symm
    · have hI : (k j : ℝ)*z i-(k i : ℝ)*z j=0 := by
        simpa only [integerPivotProjection_apply,Pi.zero_apply] using congrFun h ⟨i,hi⟩
      calc
        z i = ((k i : ℝ)*z j)/(k j : ℝ) :=
          (eq_div_iff hr).mpr (by simpa only [mul_comm] using sub_eq_zero.mp hI)
        _ = _ := by simp only [div_eq_mul_inv]; ring
  · rintro ⟨t,rfl⟩
    funext i
    change (k j : ℝ)*(t*(k i.1 : ℝ)) - (k i.1 : ℝ)*(t*(k j : ℝ)) = 0
    ring

/-- True fibers of the transpose projection are exactly affine lines
parallel to the given nonzero integer direction. -/
theorem integerPivotProjection_eq_iff (k : I → ℤ) (j : I) (hj : k j ≠ 0)
    (x y : I → ℝ) :
    integerPivotProjection k j y = integerPivotProjection k j x ↔
      ∃ t : ℝ, y = x+t • integerRealDirection k := by
  rw [← sub_eq_zero,← map_sub,integerPivotProjection_eq_zero_iff k j hj]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,(sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,add_sub_cancel_left _ _⟩

#print axioms integerPivotProjection_section
#print axioms integerPivotProjection_surjective_open
#print axioms integerPivotProjection_eq_zero_iff
#print axioms integerPivotProjection_eq_iff
end Pivot
end CannasHarness.Smooth.Ch27ActualIntegerLine
