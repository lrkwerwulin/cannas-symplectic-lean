import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalSignedSquareClock
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportSqrtJet

def bookWSignedSquareClock (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : BookWCrossSupportClock :=
  ⟨t^2,sq_nonneg _,(sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)⟩

local notation "σ" => bookWSignedSquareClock

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "m" => (bookWPhysicalAffineMomentPath (K := K))
local notation "v" => bookWPhysicalCrossLevelMoment normal bound rows
local notation "r" => bookWPhysicalCrossRaw normal bound rows
local notation "W" => bookWPhysicalAffineValue bound rows

def bookWSignedSquareRadicand (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (i : D) (t : ℝ) : ℝ :=
  ((1-t^2)*(bound i.val-q₀.val (n i))+
    t^2*(bound i.val-μ hβ (πw w.val) (n i))) / Real.pi

local notation "L" => bookWSignedSquareRadicand normal bound rows

theorem bookWSignedSquareRadicand_eq (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (i : D) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    L hβ q₀ w i t = (bound i.val-v hβ q₀ (σ t ht) w (n i)) / Real.pi := by
  unfold bookWPhysicalCrossLevelMoment
  rw [bookWPhysicalCrossMoment_slack]
  rfl

theorem bookWSignedSquareRadicand_pos (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (i : D) (hi : q₀.val (n i) < bound i.val) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < L hβ q₀ w i t := by
  rw [bookWSignedSquareRadicand_eq normal bound rows hβ q₀ w i t ht]
  exact div_pos (sub_pos.mpr
    (bookWPhysicalCrossLevelMoment_stable normal bound rows hβ q₀ (σ t ht) w i hi)) Real.pi_pos

/-- On an actual active centre slot use signed t, not |t|.
On a centre-nonzero slot the positive radicand is kept in the
same literal complex phase. The real formula is defined near
and on both sides of zero without an artificial time subtype. -/
def bookWSignedSquareRaw (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) (t : ℝ) :
    D → ℂ := by
  classical
  exact fun i => if q₀.val (n i) < bound i.val then
    ((Real.exp (Real.log (L hβ q₀ w i t) * (1/2)) / ‖w.val.val i‖ : ℝ) : ℂ) * w.val.val i
    else (t : ℂ) * w.val.val i

local notation "X" => bookWSignedSquareRaw normal bound rows

theorem bookWSignedSquareRaw_active (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (i : D) (hi : q₀.val (n i) = bound i.val) (t : ℝ) :
    X hβ q₀ w t i = (t : ℂ) * w.val.val i := by
  classical
  exact if_neg (fun h => h.ne hi)

theorem bookWSignedSquareRaw_contDiffAt (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ ∞ (X hβ q₀ w) t := by
  apply contDiffAt_pi.mpr
  intro i
  classical
  by_cases hi : q₀.val (n i) < bound i.val
  · have hc : ContDiff ℝ ∞ (L hβ q₀ w i) := by
      unfold bookWSignedSquareRadicand
      fun_prop
    have hlog : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (L hβ q₀ w i s)) t :=
      hc.contDiffAt.log (bookWSignedSquareRadicand_pos normal bound rows hβ q₀ w i hi t ht).ne'
    have he : ContDiffAt ℝ ∞ (fun s : ℝ => Real.log (L hβ q₀ w i s) * (1/2)) t :=
      hlog.mul contDiffAt_const
    have hReal : ContDiffAt ℝ ∞ (fun s : ℝ =>
        Real.exp (Real.log (L hβ q₀ w i s) * (1/2)) / ‖w.val.val i‖) t :=
      he.exp.div_const ‖w.val.val i‖
    let scale : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ (w.val.val i)
    have hC : ContDiffAt ℝ ∞ (fun s : ℝ =>
        scale (Real.exp (Real.log (L hβ q₀ w i s) * (1/2)) / ‖w.val.val i‖)) t :=
      scale.contDiff.contDiffAt.comp t hReal
    simpa only [bookWSignedSquareRaw,if_pos hi,scale,
      ContinuousLinearMap.toSpanSingleton_apply,Complex.real_smul] using hC
  · have hC : ContDiffAt ℝ ∞ (fun s : ℝ => Complex.ofRealCLM s * w.val.val i) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const
    simpa only [bookWSignedSquareRaw,if_neg hi,Complex.ofRealCLM_apply] using hC

theorem bookWSignedSquareRaw_stable_eq (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (i : D) (hi : q₀.val (n i) < bound i.val) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    X hβ q₀ w t i = r hβ q₀ (σ t ht) w i := by
  classical
  rw [bookWSignedSquareRaw,if_pos hi,bookWPhysicalCrossRaw,
    bookWPhysicalCrossScale_stable normal bound rows hβ q₀ (σ t ht) w i hi]
  rw [← bookWSignedSquareRadicand_eq normal bound rows hβ q₀ w i t ht,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos (bookWSignedSquareRadicand_pos normal bound rows hβ q₀ w i hi t ht)]

theorem bookWSignedSquareRaw_positive_eq (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hp : 0 ≤ t) :
    X hβ q₀ w t = r hβ q₀ (σ t ht) w := by
  funext i
  by_cases hi : q₀.val (n i) < bound i.val
  · exact bookWSignedSquareRaw_stable_eq normal bound rows hβ q₀ w i hi t ht
  · have hA : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWSignedSquareRaw_active normal bound rows hβ q₀ w i hA,
      bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ (σ t ht) w i hA]
    change (t : ℂ) * w.val.val i = (Real.sqrt (t^2) : ℂ) * w.val.val i
    rw [Real.sqrt_sq hp]

theorem bookWSignedSquareRaw_normSq (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (i : D) :
    Complex.normSq (X hβ q₀ w t i) = Complex.normSq (r hβ q₀ (σ t ht) w i) := by
  by_cases hi : q₀.val (n i) < bound i.val
  · rw [bookWSignedSquareRaw_stable_eq normal bound rows hβ q₀ w i hi t ht]
  · have hA : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWSignedSquareRaw_active normal bound rows hβ q₀ w i hA,
      bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ (σ t ht) w i hA,
      Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,← pow_two,← pow_two]
    change t^2 * _ = Real.sqrt (t^2)^2 * _
    rw [Real.sq_sqrt (sq_nonneg t)]

/-- The signed branch stays on the original literal affine level
even for negative time. Its moment agrees, but the quotient
point need not agree with the unsigned lift there. -/
def bookWSignedSquareLevel (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : Z := by
  refine ⟨X hβ q₀ w t,?_⟩
  intro a ha
  have he : W (X hβ q₀ w t) a = W (r hβ q₀ (σ t ht) w) a := by
    simp only [bookWPhysicalAffineValue_apply,bookWPhysicalAffineCoordinate,
      bookWSignedSquareRaw_normSq normal bound rows hβ q₀ w t ht]
  exact he.trans ((bookWPhysicalCrossInOriginalLevel normal bound rows hβ q₀ (σ t ht) w).property a ha)

theorem bookWSignedSquareLevel_moment (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    μ hβ (πw (bookWSignedSquareLevel normal bound rows hβ q₀ w t ht)) =
      m q₀.val (μ hβ (πw w.val)) (t^2) := by
  have he : μ hβ (πw (bookWSignedSquareLevel normal bound rows hβ q₀ w t ht)) =
      μ hβ (πw (bookWPhysicalCrossInOriginalLevel normal bound rows hβ q₀ (σ t ht) w)) := by
    rw [bookWPhysicalQuotientMoment_project,bookWPhysicalQuotientMoment_project]
    apply bookWPhysicalMomentAt_eq_of_row
    intro i
    rw [bookWPhysicalMomentAt_row,bookWPhysicalAffineCoordinate,bookWPhysicalAffineCoordinate]
    change bound i.val - Real.pi * Complex.normSq (X hβ q₀ w t i) =
      bound i.val - Real.pi * Complex.normSq (r hβ q₀ (σ t ht) w i)
    rw [bookWSignedSquareRaw_normSq normal bound rows hβ q₀ w t ht]
  exact he.trans (bookWPhysicalCrossInOriginalLevel_moment normal bound rows hβ q₀ (σ t ht) w)

theorem bookWSignedSquareLevel_nonnegative_eq (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) (hp : 0 ≤ t) :
    bookWSignedSquareLevel normal bound rows hβ q₀ w t ht =
      bookWPhysicalCrossInOriginalLevel normal bound rows hβ q₀ (σ t ht) w :=
  Subtype.ext (bookWSignedSquareRaw_positive_eq normal bound rows hβ q₀ w t ht hp)

#print axioms bookWSignedSquareRadicand_eq
#print axioms bookWSignedSquareRadicand_pos
#print axioms bookWSignedSquareRaw_active
#print axioms bookWSignedSquareRaw_contDiffAt
#print axioms bookWSignedSquareRaw_stable_eq
#print axioms bookWSignedSquareRaw_positive_eq
#print axioms bookWSignedSquareRaw_normSq
#print axioms bookWSignedSquareLevel_moment
#print axioms bookWSignedSquareLevel_nonnegative_eq
end CannasHarness.Chapter29LiteralBookWPhysicalSignedSquareClock
