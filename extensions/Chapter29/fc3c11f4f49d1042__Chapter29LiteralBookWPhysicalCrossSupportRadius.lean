import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "m" => bookWPhysicalCrossMoment normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows

def bookWPhysicalCrossLevelMoment (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) : V :=
  m q₀ t (μ hβ (πw w.val))

local notation "v" => bookWPhysicalCrossLevelMoment normal bound rows

theorem bookWPhysicalCrossLevelMoment_mem (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    v hβ q₀ t w ∈ P :=
  bookWPhysicalCrossMoment_mem normal bound rows q₀ t _
    (bookWPhysicalQuotientMoment_mem normal bound rows hβ (πw w.val))

theorem bookWPhysicalCrossLevelMoment_stable (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) :
    bookWPhysicalStableAt normal bound rows q₀ (v hβ q₀ t w) :=
  bookWPhysicalCrossMoment_stable normal bound rows q₀ t _ w.property

theorem bookWPhysicalCrossStableRadius_pos (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) (i : D)
    (hi : q₀.val (n i) < bound i.val) : 0 < ‖w.val.val i‖ := by
  apply norm_pos_iff.mpr
  intro hz
  exact (w.property i hi).ne
    ((bookWPhysicalQuotientMoment_project_active normal bound rows hβ w.val i).mpr hz)

/-- Keep the phase on the slots where the centre has positive
radius. On centre-zero slots use the literal square-root dilation,
even when an incoming coordinate is already zero. -/
def bookWPhysicalCrossScale (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) (i : D) : ℝ := by
  classical
  exact if q₀.val (n i) < bound i.val then
    Real.sqrt ((bound i.val - v hβ q₀ t w (n i)) / Real.pi) / ‖w.val.val i‖
    else Real.sqrt t.val

local notation "c" => bookWPhysicalCrossScale normal bound rows

theorem bookWPhysicalCrossScale_stable (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) (i : D)
    (hi : q₀.val (n i) < bound i.val) :
    c hβ q₀ t w i = Real.sqrt ((bound i.val - v hβ q₀ t w (n i)) / Real.pi) / ‖w.val.val i‖ := by
  classical
  exact if_pos hi

theorem bookWPhysicalCrossScale_active (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) (i : D)
    (hi : q₀.val (n i) = bound i.val) : c hβ q₀ t w i = Real.sqrt t.val := by
  classical
  exact if_neg (fun h => h.ne hi)

def bookWPhysicalCrossRaw (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) : D → ℂ :=
  fun i => (c hβ q₀ t w i : ℂ) * w.val.val i

local notation "r" => bookWPhysicalCrossRaw normal bound rows

theorem bookWPhysicalCrossRaw_active_formula (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀)
    (i : D) (hi : q₀.val (n i) = bound i.val) :
    r hβ q₀ t w i = (Real.sqrt t.val : ℂ) * w.val.val i := by
  rw [bookWPhysicalCrossRaw,bookWPhysicalCrossScale_active normal bound rows hβ q₀ t w i hi]

theorem bookWPhysicalCrossRaw_normSq (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀) (i : D) :
    Complex.normSq (r hβ q₀ t w i) = (bound i.val - v hβ q₀ t w (n i)) / Real.pi := by
  by_cases hi : q₀.val (n i) < bound i.val
  · have hn := bookWPhysicalCrossStableRadius_pos normal bound rows hβ q₀ w i hi
    have hh : 0 ≤ (bound i.val - v hβ q₀ t w (n i)) / Real.pi :=
      div_nonneg (sub_nonneg.mpr (bookWPhysicalCrossLevelMoment_mem normal bound rows hβ q₀ t w i))
        Real.pi_pos.le
    rw [bookWPhysicalCrossRaw,Complex.normSq_mul,Complex.normSq_ofReal,
      bookWPhysicalCrossScale_stable normal bound rows hβ q₀ t w i hi,
      ← pow_two,div_pow,Complex.normSq_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne'),
      Real.sq_sqrt hh]
  · have hact : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ t w i hact,
      Complex.normSq_mul,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt t.property.1]
    unfold bookWPhysicalCrossLevelMoment
    rw [bookWPhysicalCrossMoment_slack,hact,sub_self,mul_zero,zero_add,
      bookWPhysicalQuotientMoment_project_row]
    have he : bound i.val - (bound i.val - Real.pi * Complex.normSq (w.val.val i)) =
        Complex.normSq (w.val.val i) * Real.pi := by ring
    rw [he,← mul_assoc,mul_div_cancel_right₀ _ Real.pi_ne_zero]

theorem bookWPhysicalCrossRaw_physical_row (hβ : Surjective β) (q₀ : P) (t : τ)
    (w : Z₀ hβ q₀) (i : D) :
    bookWPhysicalAffineCoordinate bound rows (r hβ q₀ t w) i = v hβ q₀ t w (n i) := by
  rw [bookWPhysicalAffineCoordinate,bookWPhysicalCrossRaw_normSq,mul_comm Real.pi,
    div_mul_cancel₀ _ Real.pi_ne_zero]
  ring

theorem bookWPhysicalCrossScale_continuous (hβ : Surjective β) (q₀ : P) (i : D) :
    Continuous (fun z : τ × Z₀ hβ q₀ => c hβ q₀ z.1 z.2 i) := by
  by_cases hi : q₀.val (n i) < bound i.val
  · have hmoment : Continuous (fun w : Z₀ hβ q₀ => μ hβ (πw w.val)) :=
      (bookWPhysicalQuotientMoment_continuous normal bound rows hβ).comp
        ((bookWPhysicalProject_continuous normal bound rows).comp continuous_subtype_val)
    have hv : Continuous (fun z : τ × Z₀ hβ q₀ => v hβ q₀ z.1 z.2) :=
      (bookWPhysicalCrossMoment_continuous normal bound rows q₀).comp
        (continuous_fst.prodMk (hmoment.comp continuous_snd))
    have hd : Continuous (fun z : τ × Z₀ hβ q₀ => ‖z.2.val.val i‖) :=
      (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).comp
        continuous_snd).norm
    have hs : Continuous (fun z : τ × Z₀ hβ q₀ =>
        Real.sqrt ((bound i.val - v hβ q₀ z.1 z.2 (n i)) / Real.pi)) :=
      Real.continuous_sqrt.comp ((continuous_const.sub
        ((ContinuousLinearMap.apply ℝ ℝ (n i)).continuous.comp hv)).div_const Real.pi)
    apply (hs.div hd (fun z => (bookWPhysicalCrossStableRadius_pos normal bound rows hβ q₀ z.2 i hi).ne')).congr
    intro z
    exact (bookWPhysicalCrossScale_stable normal bound rows hβ q₀ z.1 z.2 i hi).symm
  · have he : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    apply (Real.continuous_sqrt.comp (continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst : τ × Z₀ hβ q₀ → τ)))).congr
    intro z
    exact (bookWPhysicalCrossScale_active normal bound rows hβ q₀ z.1 z.2 i he).symm

theorem bookWPhysicalCrossRaw_continuous (hβ : Surjective β) (q₀ : P) :
    Continuous (fun z : τ × Z₀ hβ q₀ => r hβ q₀ z.1 z.2) := by
  apply continuous_pi
  intro i
  exact (Complex.continuous_ofReal.comp (bookWPhysicalCrossScale_continuous normal bound rows hβ q₀ i)).mul
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)).comp continuous_snd)

theorem bookWPhysicalCrossScale_eq_one_of_stable_same_moment (hβ : Surjective β) (q₀ : P)
    (t : τ) (w : Z₀ hβ q₀) (i : D)
    (ht : v hβ q₀ t w = μ hβ (πw w.val)) (hi : q₀.val (n i) < bound i.val) :
    c hβ q₀ t w i = 1 := by
  rw [bookWPhysicalCrossScale_stable normal bound rows hβ q₀ t w i hi,ht]
  have he := bookWPhysicalPositiveLevel_at_moment normal bound rows hβ w.val i
  have he' : Real.sqrt ((bound i.val - μ hβ (πw w.val) (n i)) / Real.pi) = ‖w.val.val i‖ :=
    Complex.ofReal_injective he
  rw [he',div_self (bookWPhysicalCrossStableRadius_pos normal bound rows hβ q₀ w i hi).ne']

theorem bookWPhysicalCrossRaw_one (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) :
    r hβ q₀ bookWCrossSupportClockOne w = w.val.val := by
  funext i
  by_cases hi : q₀.val (n i) < bound i.val
  · have hm : v hβ q₀ bookWCrossSupportClockOne w = μ hβ (πw w.val) :=
      bookWPhysicalCrossMoment_one normal bound rows q₀ _
    rw [bookWPhysicalCrossRaw,
      bookWPhysicalCrossScale_eq_one_of_stable_same_moment normal bound rows hβ q₀ _ w i hm hi,
      Complex.ofReal_one,one_mul]
  · have hA : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ _ w i hA]
    change (Real.sqrt (1 : ℝ) : ℂ) * w.val.val i = _
    rw [Real.sqrt_one,Complex.ofReal_one,one_mul]

theorem bookWPhysicalCrossRaw_fixed (hβ : Surjective β) (q₀ : P) (t : τ) (w : Z₀ hβ q₀)
    (hw : μ hβ (πw w.val) = q₀.val) : r hβ q₀ t w = w.val.val := by
  funext i
  by_cases hi : q₀.val (n i) < bound i.val
  · have hm : v hβ q₀ t w = μ hβ (πw w.val) := by
      unfold bookWPhysicalCrossLevelMoment
      rw [hw,bookWPhysicalCrossMoment_fixed]
    rw [bookWPhysicalCrossRaw,
      bookWPhysicalCrossScale_eq_one_of_stable_same_moment normal bound rows hβ q₀ t w i hm hi,
      Complex.ofReal_one,one_mul]
  · have hA : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    have hz := (bookWPhysicalQuotientMoment_project_active normal bound rows hβ w.val i).mp
      (by rw [hw,hA])
    rw [bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ t w i hA,hz,mul_zero]

theorem bookWPhysicalCrossRaw_nonzero_time_zero_iff (hβ : Surjective β) (q₀ : P) (t : τ)
    (ht : 0 < t.val) (w : Z₀ hβ q₀) (i : D) :
    r hβ q₀ t w i = 0 ↔ w.val.val i = 0 := by
  by_cases hi : q₀.val (n i) < bound i.val
  · have hw := norm_pos_iff.mp (bookWPhysicalCrossStableRadius_pos normal bound rows hβ q₀ w i hi)
    have hq := bookWPhysicalCrossLevelMoment_stable normal bound rows hβ q₀ t w i hi
    have hr : r hβ q₀ t w i ≠ 0 := by
      intro hz
      have hp := bookWPhysicalCrossRaw_normSq normal bound rows hβ q₀ t w i
      rw [hz,Complex.normSq_zero] at hp
      exact (div_pos (sub_pos.mpr hq) Real.pi_pos).ne' hp.symm
    exact ⟨fun h => (hr h).elim,fun h => (hw h).elim⟩
  · have hA : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ t w i hA,mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne')]

#print axioms bookWPhysicalCrossLevelMoment_mem
#print axioms bookWPhysicalCrossLevelMoment_stable
#print axioms bookWPhysicalCrossStableRadius_pos
#print axioms bookWPhysicalCrossScale_stable
#print axioms bookWPhysicalCrossScale_active
#print axioms bookWPhysicalCrossRaw_active_formula
#print axioms bookWPhysicalCrossRaw_normSq
#print axioms bookWPhysicalCrossRaw_physical_row
#print axioms bookWPhysicalCrossScale_continuous
#print axioms bookWPhysicalCrossRaw_continuous
#print axioms bookWPhysicalCrossScale_eq_one_of_stable_same_moment
#print axioms bookWPhysicalCrossRaw_one
#print axioms bookWPhysicalCrossRaw_fixed
#print axioms bookWPhysicalCrossRaw_nonzero_time_zero_iff
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius
