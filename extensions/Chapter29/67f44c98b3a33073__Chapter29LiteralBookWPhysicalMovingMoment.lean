import CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology Complex
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "V" => (E →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "qAt" => bookWPhysicalMomentAt normal bound rows
local notation "d" => bookWPhysicalAffineCoordinate bound rows
local notation "s" => bookWPhysicalNormalRightInverse normal rows

private theorem bookWPhysicalMomentAt_sum (hβ : Surjective β) (w : Z) :
    qAt hβ w = ∑ i : D, d w.val i •
      (((LinearMap.proj i).comp (s hβ)).toContinuousLinearMap : V) := by
  ext u
  change bookWPhysicalAffineValue bound rows w.val (s hβ u) = _
  rw [bookWPhysicalAffineValue_apply]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change s hβ u i * d w.val i = d w.val i * s hβ u i
  exact mul_comm _ _

/-- Continuity of the true w-coordinate moment, without a chart of
the historical smooth model or a separate covector witness. -/
theorem bookWPhysicalMomentAt_continuous (hβ : Surjective β) :
    Continuous (qAt hβ) := by
  classical
  have h (i : D) : Continuous (fun w : Z => d w.val i •
      (((LinearMap.proj i).comp (s hβ)).toContinuousLinearMap : V)) := by
    have hs : Continuous (fun w : Z => d w.val i) := by
      change Continuous (fun w : Z => bound i.val - Real.pi * Complex.normSq (w.val i))
      exact continuous_const.sub (continuous_const.mul (Complex.continuous_normSq.comp
        ((continuous_apply i).comp continuous_subtype_val)))
    exact hs.smul continuous_const
  exact (continuous_finsetSum (Finset.univ : Finset D) (fun i _ => h i)).congr
    (fun w => (bookWPhysicalMomentAt_sum normal bound rows hβ w).symm)

theorem bookWPhysicalQuotientMoment_continuous (hβ : Surjective β) :
    Continuous (μ hβ) := by
  have hp : IsQuotientMap πw := isQuotientMap_quotient_mk'
  exact hp.continuous_iff.mpr (bookWPhysicalMomentAt_continuous normal bound rows hβ)

/-- The actual author root, with the original coefficient π. All
coordinates are defined on P, including at vanishing slacks. -/
def bookWPhysicalPositiveValue (q : P) : D → ℂ :=
  fun i => (Real.sqrt ((bound i.val - q.val (n i)) / Real.pi) : ℂ)

local notation "p" => bookWPhysicalPositiveValue normal bound rows

omit [Fintype K] in
theorem bookWPhysicalPositiveValue_normSq (q : P) (i : D) :
    Complex.normSq (p q i) = (bound i.val - q.val (n i)) / Real.pi := by
  have h : (0 : ℝ) ≤ (bound i.val - q.val (n i)) / Real.pi :=
    div_nonneg (sub_nonneg.mpr (q.property i)) Real.pi_pos.le
  change Complex.normSq ((Real.sqrt ((bound i.val - q.val (n i)) / Real.pi) : ℝ) : ℂ) = _
  rw [Complex.normSq_ofReal,← pow_two,Real.sq_sqrt h]

omit [Fintype K] in
theorem bookWPhysicalPositiveValue_physical_row (q : P) (i : D) :
    d (p q) i = q.val (n i) := by
  rw [bookWPhysicalAffineCoordinate,bookWPhysicalPositiveValue_normSq,mul_comm Real.pi,
    div_mul_cancel₀ _ Real.pi_ne_zero]
  ring

/-- Every true point of the physical halfspace body has a literal
positive-real representative in the actual affine kernel level. -/
def bookWPhysicalPositiveLevel (q : P) : Z := by
  refine ⟨p q,?_⟩
  intro u hu
  have he : bookWPhysicalAffineValue bound rows (p q) u = q.val (β u) := by
    rw [bookWPhysicalAffineValue_apply,bookWPhysicalRealNormal_apply]
    simp only [bookWPhysicalPositiveValue_physical_row,map_sum,map_smul,smul_eq_mul]
  rw [he,hu,map_zero]

local notation "σ" => bookWPhysicalPositiveLevel normal bound rows

theorem bookWPhysicalPositiveLevel_continuous : Continuous σ := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h : Continuous (fun q : P => (bound i.val - q.val (n i)) / Real.pi) :=
    (continuous_const.sub ((ContinuousLinearMap.apply ℝ ℝ (n i)).continuous.comp
      continuous_subtype_val)).div_const _
  exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp h)

theorem bookWPhysicalPositiveLevel_moment (hβ : Surjective β) (q : P) :
    μ hβ (πw (σ q)) = q.val := by
  rw [bookWPhysicalQuotientMoment_project]
  symm
  apply bookWPhysicalMomentAt_eq_of_row
  intro i
  exact (bookWPhysicalPositiveValue_physical_row normal bound rows q i).symm

theorem bookWPhysicalMoment_actual_range (hβ : Surjective β) : range (μ hβ) = P := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    exact bookWPhysicalQuotientMoment_mem normal bound rows hβ x
  · intro h
    exact ⟨πw (σ ⟨q,h⟩),bookWPhysicalPositiveLevel_moment normal bound rows hβ ⟨q,h⟩⟩

/-- The reference coordinate at the movable actual moment of w
is its nonnegative real norm, including every collapsed slot. -/
theorem bookWPhysicalPositiveLevel_at_moment (hβ : Surjective β) (w : Z) (i : D) :
    (σ ⟨μ hβ (πw w),bookWPhysicalQuotientMoment_mem normal bound rows hβ (πw w)⟩).val i =
      (‖w.val i‖ : ℂ) := by
  change ((Real.sqrt ((bound i.val - μ hβ (πw w) (n i)) / Real.pi) : ℝ) : ℂ) = _
  have he : (bound i.val - μ hβ (πw w) (n i)) / Real.pi = Complex.normSq (w.val i) := by
    rw [bookWPhysicalQuotientMoment_project_row]
    have h : bound i.val - (bound i.val - Real.pi * Complex.normSq (w.val i)) =
        Complex.normSq (w.val i) * Real.pi := by ring
    rw [h, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  rw [he,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

#print axioms bookWPhysicalMomentAt_continuous
#print axioms bookWPhysicalQuotientMoment_continuous
#print axioms bookWPhysicalPositiveValue_normSq
#print axioms bookWPhysicalPositiveValue_physical_row
#print axioms bookWPhysicalPositiveLevel_continuous
#print axioms bookWPhysicalPositiveLevel_moment
#print axioms bookWPhysicalMoment_actual_range
#print axioms bookWPhysicalPositiveLevel_at_moment
end CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
