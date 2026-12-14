import CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
import CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection

/-- A reverse deformation clock: one is the original point and
zero is the central moment. -/
abbrev BookWCrossSupportClock := ↥(Set.Icc (0 : ℝ) 1)

def bookWCrossSupportClockZero : BookWCrossSupportClock := ⟨0,le_rfl,zero_le_one⟩
def bookWCrossSupportClockOne : BookWCrossSupportClock := ⟨1,zero_le_one,le_rfl⟩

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
local notation "τ" => BookWCrossSupportClock

/-- Only the nonzero slots of the centre must remain nonzero;
all its zero slots are free to change support. -/
def bookWPhysicalStableAt (q₀ : P) (q : V) : Prop :=
  ∀ i : D, q₀.val (n i) < bound i.val → q (n i) < bound i.val

local notation "Stable" => bookWPhysicalStableAt normal bound rows

theorem bookWPhysicalStableAt_isOpen (q₀ : P) : IsOpen {q : V | Stable q₀ q} := by
  classical
  let U (i : D) : Set V :=
    if q₀.val (n i) < bound i.val then {q | q (n i) < bound i.val} else univ
  have he : {q : V | Stable q₀ q} = ⋂ i : D, U i := by
    ext q
    change Stable q₀ q ↔ q ∈ ⋂ i : D, U i
    rw [mem_iInter]
    constructor
    · intro h i
      by_cases hi : q₀.val (n i) < bound i.val
      · simpa only [U,if_pos hi,mem_setOf_eq] using h i hi
      · simp only [U,if_neg hi,mem_univ]
    · intro h i hi
      simpa only [U,if_pos hi,mem_setOf_eq] using h i
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : q₀.val (n i) < bound i.val
  · simp only [U,if_pos hi]
    exact isOpen_lt (ContinuousLinearMap.apply ℝ ℝ (n i)).continuous continuous_const
  · simp only [U,if_neg hi]
    exact isOpen_univ

omit [Fintype K] in
theorem bookWPhysicalStableAt_center (q₀ : P) : Stable q₀ q₀.val := fun _ hi => hi

omit [Fintype K] in
theorem bookWPhysicalStableAt_active_subset (q₀ : P) (q : V) (hq : Stable q₀ q) (i : D)
    (hi : q (n i) = bound i.val) : q₀.val (n i) = bound i.val := by
  apply le_antisymm (q₀.property i)
  exact le_of_not_gt (fun hs => (hq i hs).ne hi)

def bookWPhysicalCrossMoment (q₀ : P) (t : τ) (q : V) : V :=
  (1 - t.val) • q₀.val + t.val • q

local notation "m" => bookWPhysicalCrossMoment normal bound rows

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_slack (q₀ : P) (t : τ) (q : V) (i : D) :
    bound i.val - m q₀ t q (n i) =
      (1 - t.val) * (bound i.val - q₀.val (n i)) + t.val * (bound i.val - q (n i)) := by
  change bound i.val - ((1 - t.val) * q₀.val (n i) + t.val * q (n i)) = _
  ring

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_mem (q₀ : P) (t : τ) (q : V) (hq : q ∈ P) :
    m q₀ t q ∈ P := by
  intro i
  apply sub_nonneg.mp
  rw [bookWPhysicalCrossMoment_slack]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (q₀.property i)))
    (mul_nonneg t.property.1 (sub_nonneg.mpr (hq i)))

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_stable (q₀ : P) (t : τ) (q : V) (hq : Stable q₀ q) :
    Stable q₀ (m q₀ t q) := by
  intro i hi
  apply sub_pos.mp
  rw [bookWPhysicalCrossMoment_slack]
  by_cases ht : t.val = 0
  · simpa only [ht,sub_zero,one_mul,zero_mul,add_zero] using sub_pos.mpr hi
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hi.le))
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (sub_pos.mpr (hq i hi)))

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_zero (q₀ : P) (q : V) :
    m q₀ bookWCrossSupportClockZero q = q₀.val := by
  change (1 - (0 : ℝ)) • q₀.val + (0 : ℝ) • q = _
  rw [sub_zero,one_smul,zero_smul,add_zero]

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_one (q₀ : P) (q : V) :
    m q₀ bookWCrossSupportClockOne q = q := by
  change (1 - (1 : ℝ)) • q₀.val + (1 : ℝ) • q = _
  rw [sub_self,zero_smul,one_smul,zero_add]

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_fixed (q₀ : P) (t : τ) : m q₀ t q₀.val = q₀.val := by
  rw [bookWPhysicalCrossMoment,← add_smul,sub_add_cancel,one_smul]

omit [Fintype K] in
theorem bookWPhysicalCrossMoment_continuous (q₀ : P) :
    Continuous (fun u : τ × V => m q₀ u.1 u.2) := by
  have ht : Continuous (fun u : τ × V => u.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_snd)

/-- The actual original stable-support neighbourhood in Qw. -/
def bookWPhysicalCrossWindow (hβ : Surjective β) (q₀ : P) : Set Q :=
  {x | Stable q₀ (μ hβ x)}

local notation "U" => bookWPhysicalCrossWindow normal bound rows

theorem bookWPhysicalCrossWindow_isOpen (hβ : Surjective β) (q₀ : P) : IsOpen (U hβ q₀) :=
  (bookWPhysicalQuotientMoment_continuous normal bound rows hβ).isOpen_preimage _
    (bookWPhysicalStableAt_isOpen normal bound rows q₀)

abbrev BookWPhysicalCrossWindowLevel (hβ : Surjective β) (q₀ : P) :=
  {w : Z // Stable q₀ (μ hβ (πw w))}

local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows

def bookWPhysicalCrossProject (hβ : Surjective β) (q₀ : P) (w : Z₀ hβ q₀) : U hβ q₀ :=
  ⟨πw w.val,w.property⟩

local notation "π₀" => bookWPhysicalCrossProject normal bound rows

/-- Restrict the actual open original projection to the actual
window, still with both inherited topologies. -/
theorem bookWPhysicalCrossProject_isOpenQuotientMap (hβ : Surjective β) (q₀ : P) :
    IsOpenQuotientMap (π₀ hβ q₀) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨w,hw⟩ := bookWPhysicalProject_surjective normal bound rows x.val
    refine ⟨⟨w,?_⟩,Subtype.ext hw⟩
    rw [hw]
    exact x.property
  · exact ((bookWPhysicalProject_continuous normal bound rows).comp continuous_subtype_val).subtype_mk _
  · intro A hA
    obtain ⟨B,hB,hBA⟩ := IsInducing.subtypeVal.isOpen_iff.mp hA
    have he : π₀ hβ q₀ '' A = Subtype.val ⁻¹' (πw '' B) := by
      ext x
      constructor
      · rintro ⟨w,hw,he⟩
        change x.val ∈ πw '' B
        have hb : w.val ∈ B := by rwa [← hBA] at hw
        exact ⟨w.val,hb,congrArg Subtype.val he⟩
      · rintro ⟨w,hw,he⟩
        have hs : Stable q₀ (μ hβ (πw w)) := he ▸ x.property
        refine ⟨⟨w,hs⟩,?_,Subtype.ext he⟩
        rw [← hBA]
        exact hw
    rw [he]
    exact continuous_subtype_val.isOpen_preimage _
      ((bookWPhysicalProject_isOpenQuotientMap normal bound rows).isOpenMap _ hB)

theorem bookWPhysicalCrossWindow_contains_central_fibre (hβ : Surjective β) (q₀ : P) (x : Q)
    (hx : μ hβ x = q₀.val) : x ∈ U hβ q₀ := by
  change Stable q₀ (μ hβ x)
  rw [hx]
  exact bookWPhysicalStableAt_center normal bound rows q₀

#print axioms bookWPhysicalStableAt_isOpen
#print axioms bookWPhysicalStableAt_center
#print axioms bookWPhysicalStableAt_active_subset
#print axioms bookWPhysicalCrossMoment_slack
#print axioms bookWPhysicalCrossMoment_mem
#print axioms bookWPhysicalCrossMoment_stable
#print axioms bookWPhysicalCrossMoment_zero
#print axioms bookWPhysicalCrossMoment_one
#print axioms bookWPhysicalCrossMoment_fixed
#print axioms bookWPhysicalCrossMoment_continuous
#print axioms bookWPhysicalCrossWindow_isOpen
#print axioms bookWPhysicalCrossProject_isOpenQuotientMap
#print axioms bookWPhysicalCrossWindow_contains_central_fibre
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
