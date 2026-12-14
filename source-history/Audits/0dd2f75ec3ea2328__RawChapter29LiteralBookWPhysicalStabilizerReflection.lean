import CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookWPhysicalStabilizerReflection
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection

section Actual
variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "C" => (fun B : Set D => Submodule.span ℝ (n '' B))

theorem raw_true_period_line_recovers_active_normals (hβ : Surjective β) (x : Q) (v : K → ℝ) :
    (∀ t : ℝ, literalBookStockPeriod K (t • v) ∈ H hβ x) ↔ v ∈ C (A (p hβ x)) := by
  rw [bookWPhysicalFullStabilizer_period_line_iff normal bound rows hβ x v]
  exact Iff.of_eq (congrArg (fun S : Submodule ℝ (K → ℝ) => v ∈ S)
    (bookWPhysicalActiveRealSpace_eq_span normal bound rows (p hβ x)))

theorem raw_full_subgroups_reflect_true_real_spans (hβ : Surjective β) (x y : Q) :
    H hβ x ≤ H hβ y ↔ C (A (p hβ x)) ≤ C (A (p hβ y)) :=
  bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal bound rows hβ x y

theorem raw_true_common_face_reflects_support (hβ : Surjective β) (x y : Q) (q : P)
    (hx : A (p hβ x) ⊆ A q) (hy : A (p hβ y) ⊆ A q)
    (hi : LinearIndepOn ℝ n (A q)) :
    H hβ x = H hβ y ↔ A (p hβ x) = A (p hβ y) :=
  bookWPhysicalFullStabilizer_eq_iff_common_face_active_eq normal bound rows hβ x y q hx hy hi

theorem raw_true_same_type_closures_disjoint (hβ : Surjective β) (x y : Q)
    (hi : ∀ q : P, LinearIndepOn ℝ n (A q))
    (hh : H hβ x = H hβ y) (hne : A (p hβ x) ≠ A (p hβ y)) :
    Disjoint (closure (Y hβ (A (p hβ x)))) (closure (Y hβ (A (p hβ y)))) :=
  bookWPhysicalSameStabilizer_distinctSupports_disjointClosures normal bound rows hβ x y hi hh hne
end Actual

section OriginalInterval
private def pairNormal (i : Fin 2) (_ : Unit) : ℤ := if i = 0 then -1 else 1
private def pairBound : Fin 2 → ℝ := fun _ => 1
private def pairRows : Finset (Fin 2) := Finset.univ
local notation "D" => ↥pairRows
local notation "P" => bookWPhysicalHalfspace pairNormal pairBound pairRows
local notation "Q" => BookWPhysicalOrbitQuotient pairNormal pairBound pairRows
local notation "β" => bookWPhysicalRealNormal pairNormal pairRows
local notation "n" => bookWPhysicalNormalRow pairNormal pairRows
local notation "A" => bookWPhysicalExactActiveSet pairNormal pairBound pairRows
local notation "H" => bookWPhysicalResidualStabilizer pairNormal pairBound pairRows
local notation "p" => bookWPhysicalRelativeMoment pairNormal pairBound pairRows
local notation "C" => (fun B : Set D => Submodule.span ℝ (n '' B))

private def leftRow : D := ⟨0,Finset.mem_univ 0⟩
private def rightRow : D := ⟨1,Finset.mem_univ 1⟩

private theorem leftRow_real : n leftRow = fun _ : Unit => (-1 : ℝ) := by
  funext k
  norm_num [bookWPhysicalNormalRow,pairNormal,leftRow]

private theorem rightRow_real : n rightRow = fun _ : Unit => (1 : ℝ) := by
  funext k
  norm_num [bookWPhysicalNormalRow,pairNormal,rightRow]

private theorem pairNormal_onto : Surjective β := by
  classical
  intro v
  refine ⟨v () • Pi.single rightRow (1 : ℝ),?_⟩
  rw [map_smul,bookWPhysicalRealNormal_single,rightRow_real]
  funext k
  cases k
  exact mul_one _

private def pairLabel (t : ℝ) (hl : -1 ≤ t) (hh : t ≤ 1) : P :=
  ⟨t • ContinuousLinearMap.proj (),by
    intro i
    change t * ((pairNormal i.val () : ℤ) : ℝ) ≤ 1
    by_cases hi : i.val = 0
    · simp only [pairNormal,if_pos hi,Int.cast_neg,Int.cast_one,mul_neg_one]
      linarith
    · simpa only [pairNormal,if_neg hi,Int.cast_one,mul_one] using hh⟩

private def leftLabel : P := pairLabel (-1) le_rfl (by norm_num)
private def rightLabel : P := pairLabel 1 (by norm_num) le_rfl

private theorem leftRow_left_active : leftRow ∈ A leftLabel := by
  change leftLabel.val (n leftRow) = 1
  rw [leftRow_real]
  change (-1 : ℝ) * (-1) = 1
  norm_num

private theorem rightRow_right_active : rightRow ∈ A rightLabel := by
  change rightLabel.val (n rightRow) = 1
  rw [rightRow_real]
  change (1 : ℝ) * 1 = 1
  norm_num

private theorem leftRow_right_inactive : leftRow ∉ A rightLabel := by
  change rightLabel.val (n leftRow) ≠ 1
  rw [leftRow_real]
  change (1 : ℝ) * (-1) ≠ 1
  norm_num

private theorem span_top_of_active_unit (q : P) (i : D) (hi : i ∈ A q) (h : n i () ≠ 0) :
    C (A q) = ⊤ := by
  apply top_unique
  intro v _
  have hv : n i ∈ C (A q) := Submodule.subset_span ⟨i,hi,rfl⟩
  have he : (v () / n i ()) • n i = v := by
    funext k
    cases k
    exact div_mul_cancel₀ _ h
  rw [← he]
  exact (C (A q)).smul_mem _ hv

private theorem left_span : C (A leftLabel) = ⊤ :=
  span_top_of_active_unit leftLabel leftRow leftRow_left_active (by rw [leftRow_real]; norm_num)

private theorem right_span : C (A rightLabel) = ⊤ :=
  span_top_of_active_unit rightLabel rightRow rightRow_right_active (by rw [rightRow_real]; norm_num)

/-- Genuine opposite endpoints in the original two-facet w quotient
have the same whole stabilizer but different retained active rows.
Their difference cannot be diagnosed from their subgroup alone. -/
theorem raw_actual_interval_same_stabilizer_different_supports :
    ∃ x y : Q, p pairNormal_onto x = leftLabel ∧ p pairNormal_onto y = rightLabel ∧
      H pairNormal_onto x = H pairNormal_onto y ∧ A (p pairNormal_onto x) ≠ A (p pairNormal_onto y) := by
  let s := bookWPhysicalTranslatedMomentSection pairNormal pairBound pairRows pairNormal_onto 0
  let x := s leftLabel
  let y := s rightLabel
  have hs := bookWPhysicalTranslatedMomentSection_rightInverse pairNormal pairBound pairRows pairNormal_onto 0
  have hx : p pairNormal_onto x = leftLabel := hs leftLabel
  have hy : p pairNormal_onto y = rightLabel := hs rightLabel
  refine ⟨x,y,hx,hy,?_,?_⟩
  · apply le_antisymm
    · apply (bookWPhysicalFullStabilizer_le_iff_activeNormalSpan pairNormal pairBound pairRows
        pairNormal_onto x y).mpr
      rw [hx,hy,left_span,right_span]
    · apply (bookWPhysicalFullStabilizer_le_iff_activeNormalSpan pairNormal pairBound pairRows
        pairNormal_onto y x).mpr
      rw [hx,hy,left_span,right_span]
  · intro h
    rw [hx,hy] at h
    exact leftRow_right_inactive (h ▸ leftRow_left_active)

theorem raw_actual_interval_no_common_active_face :
    ¬ ∃ q : P, A leftLabel ⊆ A q ∧ A rightLabel ⊆ A q := by
  rintro ⟨q,hl,hr⟩
  have hm : q.val (n leftRow) = 1 := hl leftRow_left_active
  have hp : q.val (n rightRow) = 1 := hr rightRow_right_active
  have he : n leftRow = -(n rightRow) := by
    rw [leftRow_real,rightRow_real]
    rfl
  rw [he,map_neg,hp] at hm
  norm_num at hm
end OriginalInterval

#print axioms raw_true_period_line_recovers_active_normals
#print axioms raw_full_subgroups_reflect_true_real_spans
#print axioms raw_true_common_face_reflects_support
#print axioms raw_true_same_type_closures_disjoint
#print axioms raw_actual_interval_same_stabilizer_different_supports
#print axioms raw_actual_interval_no_common_active_face
end RawChapter29LiteralBookWPhysicalStabilizerReflection
