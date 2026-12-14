import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section

open Set Function Topology Complex
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "W" => bookWPhysicalAffineValue bound rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "m" => bookWPhysicalCrossMoment normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "c" => bookWPhysicalCrossScale normal bound rows
local notation "r" => bookWPhysicalCrossRaw normal bound rows
local notation "v" => bookWPhysicalCrossLevelMoment normal bound rows

/-- The rescaled w-vector genuinely satisfies the original affine
kernel equation, not a supplied parametrization of a level. -/
def bookWPhysicalCrossInOriginalLevel (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) : Z := by
  refine ⟨r hβ q₀ t w,?_⟩
  intro u hu
  have he : W (r hβ q₀ t w) u = v hβ q₀ t w (β u) := by
    rw [bookWPhysicalAffineValue_apply,bookWPhysicalRealNormal_apply]
    simp only [bookWPhysicalCrossRaw_physical_row,map_sum,map_smul,smul_eq_mul]
  rw [he,hu,map_zero]

local notation "L" => bookWPhysicalCrossInOriginalLevel normal bound rows

theorem bookWPhysicalCrossInOriginalLevel_moment (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    μ hβ (πw (L hβ q₀ t w)) = v hβ q₀ t w := by
  rw [bookWPhysicalQuotientMoment_project]
  symm
  apply bookWPhysicalMomentAt_eq_of_row
  intro i
  exact (bookWPhysicalCrossRaw_physical_row normal bound rows hβ q₀ t w i).symm

/-- Actual closed-interval deformation of the entire original
stable-support level window into itself. -/
def bookWPhysicalCrossLevel (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    Z₀ hβ q₀ :=
  ⟨L hβ q₀ t w,by
    rw [bookWPhysicalCrossInOriginalLevel_moment]
    exact bookWPhysicalCrossLevelMoment_stable normal bound rows hβ q₀ t w⟩

local notation "F" => bookWPhysicalCrossLevel normal bound rows

theorem bookWPhysicalCrossLevel_moment (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    μ hβ (πw (F hβ q₀ t w).val) = m q₀ t (μ hβ (πw w.val)) :=
  bookWPhysicalCrossInOriginalLevel_moment normal bound rows hβ q₀ t w

theorem bookWPhysicalCrossLevel_continuous (hβ : Surjective β) (q₀ : P) :
    Continuous (fun z : τ × Z₀ hβ q₀ => F hβ q₀ z.1 z.2) :=
  ((bookWPhysicalCrossRaw_continuous normal bound rows hβ q₀).subtype_mk _).subtype_mk _

theorem bookWPhysicalCrossLevel_one (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) :
    F hβ q₀ bookWCrossSupportClockOne w = w :=
  Subtype.ext (Subtype.ext (bookWPhysicalCrossRaw_one normal bound rows hβ q₀ w))

theorem bookWPhysicalCrossLevel_fixed (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀)
    (hw : μ hβ (πw w.val) = q₀.val) : F hβ q₀ t w = w :=
  Subtype.ext (Subtype.ext (bookWPhysicalCrossRaw_fixed normal bound rows hβ q₀ t w hw))

theorem bookWPhysicalCrossLevel_zero_moment (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) :
    μ hβ (πw (F hβ q₀ bookWCrossSupportClockZero w).val) = q₀.val := by
  rw [bookWPhysicalCrossLevel_moment,bookWPhysicalCrossMoment_zero]

theorem bookWPhysicalCrossLevel_zero_coordinate_iff (hβ : Surjective β) (q₀ : P)
    (w : Z₀ hβ q₀) (i : D) :
    (F hβ q₀ bookWCrossSupportClockZero w).val.val i = 0 ↔ q₀.val (n i) = bound i.val := by
  rw [← bookWPhysicalCrossLevel_zero_moment normal bound rows hβ q₀ w]
  exact (bookWPhysicalQuotientMoment_project_active normal bound rows hβ
    (F hβ q₀ bookWCrossSupportClockZero w).val i).symm

theorem bookWPhysicalCrossLevel_active_positive_time_iff (hβ : Surjective β) (q₀ : P) (t : τ)
    (ht : 0 < t.val) (w : Z₀ hβ q₀) (i : D) :
    μ hβ (πw (F hβ q₀ t w).val) (n i) = bound i.val ↔ μ hβ (πw w.val) (n i) = bound i.val := by
  rw [bookWPhysicalQuotientMoment_project_active,bookWPhysicalQuotientMoment_project_active]
  exact bookWPhysicalCrossRaw_nonzero_time_zero_iff normal bound rows hβ q₀ t ht w i

/-- A genuine original full phase preserves this stable-support
window before taking the normal-kernel quotient. -/
def bookWPhysicalCrossWindowRotation (hβ : Surjective β) (q₀ : P) (a : S) (w : Z₀ hβ q₀) :
    Z₀ hβ q₀ :=
  ⟨R a w.val,by
    rw [bookWPhysicalQuotientMoment_project,bookWPhysicalMomentAt_rotation,
      ← bookWPhysicalQuotientMoment_project]
    exact w.property⟩

local notation "R₀" => bookWPhysicalCrossWindowRotation normal bound rows

theorem bookWPhysicalCrossWindowRotation_level (hβ : Surjective β) (q₀ : P) (a : S) (w : Z₀ hβ q₀) :
    (R₀ hβ q₀ a w).val = R a w.val := rfl

theorem bookWPhysicalCrossWindowRotation_moment (hβ : Surjective β) (q₀ : P)
    (a : S) (w : Z₀ hβ q₀) : μ hβ (πw (R₀ hβ q₀ a w).val) = μ hβ (πw w.val) := by
  rw [bookWPhysicalCrossWindowRotation_level,bookWPhysicalQuotientMoment_project,
    bookWPhysicalQuotientMoment_project,bookWPhysicalMomentAt_rotation]

theorem bookWPhysicalCrossScale_rotation (hβ : Surjective β) (q₀ : P) (t : τ)
    (a : S) (w : Z₀ hβ q₀) (i : D) :
    c hβ q₀ t (R₀ hβ q₀ a w) i = c hβ q₀ t w i := by
  have hmoment : v hβ q₀ t (R₀ hβ q₀ a w) = v hβ q₀ t w := by
    unfold bookWPhysicalCrossLevelMoment
    rw [bookWPhysicalCrossWindowRotation_moment]
  have hN : ‖(R₀ hβ q₀ a w).val.val i‖ = ‖w.val.val i‖ := by
    rw [bookWPhysicalCrossWindowRotation_level,bookWPhysicalLevelRotation_eq,
      norm_mul,bookPhase_norm,one_mul]
  by_cases hi : q₀.val (n i) < bound i.val
  · rw [bookWPhysicalCrossScale_stable normal bound rows hβ q₀ t _ i hi,
      bookWPhysicalCrossScale_stable normal bound rows hβ q₀ t w i hi,hmoment,hN]
  · have hA : q₀.val (n i) = bound i.val :=
      le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWPhysicalCrossScale_active normal bound rows hβ q₀ t _ i hA,
      bookWPhysicalCrossScale_active normal bound rows hβ q₀ t w i hA]

theorem bookWPhysicalCrossLevel_equivariant (hβ : Surjective β) (q₀ : P) (t : τ)
    (a : S) (w : Z₀ hβ q₀) :
    F hβ q₀ t (R₀ hβ q₀ a w) = R₀ hβ q₀ a (F hβ q₀ t w) := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change r hβ q₀ t (R₀ hβ q₀ a w) i = (R a (F hβ q₀ t w).val).val i
  rw [bookWPhysicalCrossRaw,bookWPhysicalCrossScale_rotation,bookWPhysicalCrossWindowRotation_level,
    bookWPhysicalLevelRotation_eq,bookWPhysicalLevelRotation_eq]
  change (c hβ q₀ t w i : ℂ) * (_ * w.val.val i) = _ * ((c hβ q₀ t w i : ℂ) * w.val.val i)
  rw [mul_left_comm]

#print axioms bookWPhysicalCrossInOriginalLevel_moment
#print axioms bookWPhysicalCrossLevel_moment
#print axioms bookWPhysicalCrossLevel_continuous
#print axioms bookWPhysicalCrossLevel_one
#print axioms bookWPhysicalCrossLevel_fixed
#print axioms bookWPhysicalCrossLevel_zero_moment
#print axioms bookWPhysicalCrossLevel_zero_coordinate_iff
#print axioms bookWPhysicalCrossLevel_active_positive_time_iff
#print axioms bookWPhysicalCrossWindowRotation_level
#print axioms bookWPhysicalCrossWindowRotation_moment
#print axioms bookWPhysicalCrossScale_rotation
#print axioms bookWPhysicalCrossLevel_equivariant
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
