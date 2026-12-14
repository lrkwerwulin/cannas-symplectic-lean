import CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookWPhysicalOrbitFrontier
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier

section Literal
variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A₀" => bookWPhysicalExactActiveSet normal bound rows
local notation "S" => bookWPhysicalBaseSupport normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "Yc" => bookWPhysicalOrbitActiveFace normal bound rows
local notation "Stab" => bookWPhysicalResidualStabilizer normal bound rows

theorem raw_section_through_actual_x (hβ : Surjective β) (x : Q) :
    ∃ a : T,
      let s : P → Q := fun q => bookWPhysicalResidualRotation normal bound rows hβ a
        (πw (bookWPhysicalPositiveLevel normal bound rows q))
      Continuous s ∧ (∀ q : P, μ hβ (s q) = q.val) ∧ s (p hβ x) = x := by
  obtain ⟨a,ha⟩ := bookWPhysicalTranslatedMomentSection_through normal bound rows hβ x
  exact ⟨a,bookWPhysicalTranslatedMomentSection_continuous normal bound rows hβ a,
    fun q => congrArg Subtype.val (bookWPhysicalTranslatedMomentSection_rightInverse normal bound rows hβ a q),
    ha⟩

theorem raw_same_moment_relative_open_proper (hβ : Surjective β) :
    IsOpenQuotientMap (p hβ) ∧ IsProperMap (p hβ) :=
  ⟨bookWPhysicalRelativeMoment_isOpenQuotientMap normal bound rows hβ,
    bookWPhysicalRelativeMoment_isProperMap normal bound rows hβ⟩

theorem raw_original_phase_filling_proper (hβ : Surjective β) :
    IsProperMap (fun z : P × T => bookWPhysicalResidualRotation normal bound rows hβ z.2
      (πw (bookWPhysicalPositiveLevel normal bound rows z.1))) :=
  bookWPhysicalRelativePhaseMap_isProperMap normal bound rows hβ

theorem raw_arbitrary_relative_base_closure (hβ : Surjective β) (B : Set P) :
    closure (p hβ ⁻¹' B) = p hβ ⁻¹' closure B :=
  (bookWPhysicalRelativeMoment_preimage_closure normal bound rows hβ B).symm

theorem raw_actual_all_support_closure_points (hβ : Surjective β) (A : Set D) (ha : (S A).Nonempty)
    (x : Q) :
    x ∈ closure {y : Q | bookWPhysicalActivePattern normal bound rows A (μ hβ y)} ↔
      ∀ i : D, i ∈ A → μ hβ x (n i) = bound i.val := by
  rw [← bookWPhysicalOrbitSupport_eq_original_pattern normal bound rows hβ A,
    bookWPhysicalOrbitSupport_closure normal bound rows hβ A ha]
  rfl

theorem raw_whole_relative_face_open_dense (hβ : Surjective β) (A : Set D) (ha : (S A).Nonempty) :
    IsOpen {x : Yc hβ A | x.val ∈ Y hβ A} ∧ Dense {x : Yc hβ A | x.val ∈ Y hβ A} :=
  ⟨bookWPhysicalOrbitSupport_relativeOpen normal bound rows hβ A,
    bookWPhysicalOrbitSupport_relativeDense normal bound rows hβ A ha⟩

theorem raw_exact_attained_incidence (hβ : Surjective β) (A B : Set D)
    (ha : (S A).Nonempty) (hb : (Y hβ B).Nonempty) :
    Y hβ B ⊆ closure (Y hβ A) ↔ A ⊆ B :=
  bookWPhysicalOrbitSupport_frontier_incidence normal bound rows hβ A B ha hb

theorem raw_true_full_stabilizer_inclusion (hβ : Surjective β) (A : Set D) (x y : Q)
    (hx : x ∈ Y hβ A) (hy : y ∈ closure (Y hβ A)) : Stab hβ x ≤ Stab hβ y :=
  bookWPhysicalOrbitSupport_stabilizer_monotone normal bound rows hβ A x y hx hy
end Literal

section Unbounded
private def rayNormal : Unit → Unit → ℤ := fun _ _ => -1
private def rayBound : Unit → ℝ := fun _ => 0
private def rayRows : Finset Unit := Finset.univ
local notation "D" => ↥rayRows
local notation "P" => bookWPhysicalHalfspace rayNormal rayBound rayRows
local notation "Q" => BookWPhysicalOrbitQuotient rayNormal rayBound rayRows
local notation "β" => bookWPhysicalRealNormal rayNormal rayRows
local notation "p" => bookWPhysicalRelativeMoment rayNormal rayBound rayRows
local notation "A₀" => bookWPhysicalExactActiveSet rayNormal rayBound rayRows
local notation "Y" => bookWPhysicalOrbitSupport rayNormal rayBound rayRows
local notation "Yc" => bookWPhysicalOrbitActiveFace rayNormal rayBound rayRows

private theorem rayNormal_onto : Surjective β := by
  classical
  intro v
  let i : D := ⟨(),Finset.mem_univ ()⟩
  refine ⟨(-v ()) • Pi.single i (1 : ℝ),?_⟩
  rw [map_smul,bookWPhysicalRealNormal_single]
  funext k
  cases k
  change (-v ()) * ((-1 : ℤ) : ℝ) = v ()
  norm_num

private def rayLabel (t : ℝ) (ht : 0 ≤ t) : P :=
  ⟨t • ContinuousLinearMap.proj (),by
    intro j
    change t * ((-1 : ℤ) : ℝ) ≤ 0
    simpa only [Int.cast_neg,Int.cast_one,mul_neg_one,neg_nonpos] using ht⟩

/-- Nonvacuous omitted-compactness test on the actual single
signed-row author w quotient with its positive ray of moments. -/
theorem raw_actual_unbounded_moment_is_proper : (¬ IsCompact P) ∧ IsProperMap (p rayNormal_onto) := by
  refine ⟨?_,bookWPhysicalRelativeMoment_isProperMap rayNormal rayBound rayRows rayNormal_onto⟩
  intro hP
  let v : Unit → ℝ := fun _ => 1
  obtain ⟨b,hb⟩ := (hP.image (ContinuousLinearMap.apply ℝ ℝ v).continuous).bddAbove
  let t : ℝ := max 0 (b+1)
  let q := rayLabel t (le_max_left _ _)
  have hq : q.val v = t := by
    change t * 1 = t
    exact mul_one t
  have ht : t ≤ b := hb ⟨q.val,q.property,hq⟩
  have ht' : b+1 ≤ t := le_max_right _ _
  linarith

theorem raw_actual_unbounded_boundary_reached_by_open_stratum :
    ∃ x : Q, A₀ (p rayNormal_onto x) = Set.univ ∧ x ∈ closure (Y rayNormal_onto ∅) := by
  let q₀ := rayLabel 0 le_rfl
  let q₁ := rayLabel 1 zero_le_one
  let x : Q := bookWPhysicalTranslatedMomentSection rayNormal rayBound rayRows rayNormal_onto 0 q₀
  have hx : p rayNormal_onto x = q₀ :=
    bookWPhysicalTranslatedMomentSection_rightInverse rayNormal rayBound rayRows rayNormal_onto 0 q₀
  refine ⟨x,?_,?_⟩
  · rw [hx]
    ext i
    change (0 : ℝ) * ((-1 : ℤ) : ℝ) = 0 ↔ i ∈ (Set.univ : Set D)
    simp
  · have h1 : A₀ q₁ = ∅ := by
      ext i
      change (1 : ℝ) * ((-1 : ℤ) : ℝ) = 0 ↔ i ∈ (∅ : Set D)
      norm_num
    rw [bookWPhysicalOrbitSupport_closure rayNormal rayBound rayRows rayNormal_onto _ ⟨q₁,h1⟩]
    change (∅ : Set D) ⊆ A₀ (p rayNormal_onto x)
    exact Set.empty_subset _
end Unbounded

#print axioms raw_section_through_actual_x
#print axioms raw_same_moment_relative_open_proper
#print axioms raw_original_phase_filling_proper
#print axioms raw_arbitrary_relative_base_closure
#print axioms raw_actual_all_support_closure_points
#print axioms raw_whole_relative_face_open_dense
#print axioms raw_exact_attained_incidence
#print axioms raw_true_full_stabilizer_inclusion
#print axioms raw_actual_unbounded_moment_is_proper
#print axioms raw_actual_unbounded_boundary_reached_by_open_stratum
end RawChapter29LiteralBookWPhysicalOrbitFrontier
