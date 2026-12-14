import CannasHarness.Chapter29LiteralBookWPhysicalOrbitTypeComponents

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookWPhysicalOrbitTypeComponents
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportPaths
open CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitTypeComponents

section Literal
variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "L" => bookWPhysicalOrbitTypeLocus normal bound rows

theorem raw_path_with_literal_middle_support (hβ : Surjective β) (x y : Q) :
    ∃ γ : Path x y, ∀ t : BookWCrossSupportClock, 0 < t.val → t.val < 1 →
      A (p hβ (γ t)) = A (p hβ x) ∩ A (p hβ y) := by
  obtain ⟨γ,_,hγ⟩ := bookWPhysical_exists_support_segment_path normal bound rows hβ x y
  exact ⟨γ,hγ⟩

theorem raw_affine_common_face_reflects_full_order_without_independence
    (hβ : Surjective β) (x y : Q) (q : P)
    (hx : A (p hβ x) ⊆ A q) (hy : A (p hβ y) ⊆ A q) :
    H hβ x ≤ H hβ y ↔ A (p hβ x) ⊆ A (p hβ y) :=
  bookWPhysicalFullStabilizer_le_iff_actualActiveSubset_at_commonFace normal bound rows hβ x y q hx hy

theorem raw_actual_both_component_subsets_equal_support (hβ : Surjective β)
    (J : AddSubgroup T) (x : Q) (hx : H hβ x = J) :
    connectedComponentIn (L hβ J) x = Y hβ (A (p hβ x)) ∧
      pathComponentIn (L hβ J) x = Y hβ (A (p hβ x)) :=
  ⟨bookWPhysicalOrbitType_connectedComponentIn normal bound rows hβ J x hx,
    bookWPhysicalOrbitType_pathComponentIn normal bound rows hβ J x hx⟩
end Literal

section RedundantOriginalInterval
private def normal₃ (i : Fin 3) (_ : Unit) : ℤ := if i = 0 then -1 else 1
private def bound₃ : Fin 3 → ℝ := fun _ => 1
private def rows₃ : Finset (Fin 3) := Finset.univ
local notation "D" => ↥rows₃
local notation "P" => bookWPhysicalHalfspace normal₃ bound₃ rows₃
local notation "Q" => BookWPhysicalOrbitQuotient normal₃ bound₃ rows₃
local notation "β" => bookWPhysicalRealNormal normal₃ rows₃
local notation "n" => bookWPhysicalNormalRow normal₃ rows₃
local notation "A" => bookWPhysicalExactActiveSet normal₃ bound₃ rows₃
local notation "H" => bookWPhysicalResidualStabilizer normal₃ bound₃ rows₃
local notation "p" => bookWPhysicalRelativeMoment normal₃ bound₃ rows₃
local notation "L" => bookWPhysicalOrbitTypeLocus normal₃ bound₃ rows₃
local notation "C" => (fun B : Set D => Submodule.span ℝ (n '' B))

private def lower : D := ⟨0,Finset.mem_univ 0⟩
private def upper₁ : D := ⟨1,Finset.mem_univ 1⟩
private def upper₂ : D := ⟨2,Finset.mem_univ 2⟩

private theorem lower_real : n lower = fun _ : Unit => (-1 : ℝ) := by
  funext k
  norm_num [bookWPhysicalNormalRow,normal₃,lower]

private theorem upper_real (i : D) (hi : i.val ≠ 0) : n i = fun _ : Unit => (1 : ℝ) := by
  funext k
  norm_num [bookWPhysicalNormalRow,normal₃,hi]

private theorem onto₃ : Surjective β := by
  classical
  intro v
  refine ⟨v () • Pi.single upper₁ (1 : ℝ),?_⟩
  rw [map_smul,bookWPhysicalRealNormal_single,upper_real upper₁ (by decide)]
  funext k
  cases k
  exact mul_one _

private def label (t : ℝ) (hl : -1 ≤ t) (hh : t ≤ 1) : P :=
  ⟨t • ContinuousLinearMap.proj (),by
    intro i
    change t * ((normal₃ i.val () : ℤ) : ℝ) ≤ 1
    by_cases hi : i.val = 0
    · simp only [normal₃,if_pos hi,Int.cast_neg,Int.cast_one,mul_neg_one]
      linarith
    · simpa only [normal₃,if_neg hi,Int.cast_one,mul_one] using hh⟩

private def qminus : P := label (-1) le_rfl (by norm_num)
private def qplus : P := label 1 (by norm_num) le_rfl

private theorem lower_minus_active : lower ∈ A qminus := by
  change qminus.val (n lower) = 1
  rw [lower_real]
  change (-1 : ℝ) * (-1) = 1
  norm_num

private theorem lower_plus_inactive : lower ∉ A qplus := by
  change qplus.val (n lower) ≠ 1
  rw [lower_real]
  change (1 : ℝ) * (-1) ≠ 1
  norm_num

private theorem upper_plus_active (i : D) (hi : i.val ≠ 0) : i ∈ A qplus := by
  change qplus.val (n i) = 1
  rw [upper_real i hi]
  change (1 : ℝ) * 1 = 1
  norm_num

private theorem active_plus_dependent : ¬LinearIndepOn ℝ n (A qplus) := by
  intro h
  let i : A qplus := ⟨upper₁,upper_plus_active upper₁ (by decide)⟩
  let j : A qplus := ⟨upper₂,upper_plus_active upper₂ (by decide)⟩
  have he : n i.val = n j.val := (upper_real upper₁ (by decide)).trans (upper_real upper₂ (by decide)).symm
  have hid : i = j := h.linearIndependent.injective he
  have hv : (1 : Fin 3) = 2 := congrArg (fun k : A qplus => k.val.val) hid
  exact (by decide : (1 : Fin 3) ≠ 2) hv

private theorem endpoint_span (q : P) (i : D) (hi : i ∈ A q) (h : n i () ≠ 0) :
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

/-- The original interval presentation now has a genuinely dependent
active family at its upper endpoint (two different retained rows).
The physical endpoints still have equal full stabilizers and are in
different components of that actual exact-stabilizer locus. -/
theorem raw_redundant_actual_interval_distinct_equal_type_components :
    ∃ x y : Q, p onto₃ x = qminus ∧ p onto₃ y = qplus ∧
      ¬LinearIndepOn ℝ n (A (p onto₃ y)) ∧ H onto₃ x = H onto₃ y ∧
      y ∉ connectedComponentIn (L onto₃ (H onto₃ x)) x ∧
      y ∉ pathComponentIn (L onto₃ (H onto₃ x)) x := by
  let s := bookWPhysicalTranslatedMomentSection normal₃ bound₃ rows₃ onto₃ 0
  let x := s qminus
  let y := s qplus
  have hs := bookWPhysicalTranslatedMomentSection_rightInverse normal₃ bound₃ rows₃ onto₃ 0
  have hx : p onto₃ x = qminus := hs qminus
  have hy : p onto₃ y = qplus := hs qplus
  have hs₀ := endpoint_span qminus lower lower_minus_active (by rw [lower_real]; norm_num)
  have hs₁ := endpoint_span qplus upper₁ (upper_plus_active upper₁ (by decide))
    (by rw [upper_real upper₁ (by decide)]; norm_num)
  have hxy : H onto₃ x = H onto₃ y := by
    apply le_antisymm
    · apply (bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal₃ bound₃ rows₃ onto₃ x y).mpr
      rw [hx,hy,hs₀,hs₁]
    · apply (bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal₃ bound₃ rows₃ onto₃ y x).mpr
      rw [hx,hy,hs₀,hs₁]
  have hN : y ∉ bookWPhysicalOrbitSupport normal₃ bound₃ rows₃ onto₃ (A (p onto₃ x)) := by
    intro h
    change A (p onto₃ y) = A (p onto₃ x) at h
    rw [hx,hy] at h
    exact lower_plus_inactive (h.symm ▸ lower_minus_active)
  refine ⟨x,y,hx,hy,hy.symm ▸ active_plus_dependent,hxy,?_,?_⟩
  · rw [bookWPhysicalOrbitType_connectedComponentIn normal₃ bound₃ rows₃ onto₃ _ x rfl]
    exact hN
  · rw [bookWPhysicalOrbitType_pathComponentIn normal₃ bound₃ rows₃ onto₃ _ x rfl]
    exact hN
end RedundantOriginalInterval

#print axioms raw_path_with_literal_middle_support
#print axioms raw_affine_common_face_reflects_full_order_without_independence
#print axioms raw_actual_both_component_subsets_equal_support
#print axioms raw_redundant_actual_interval_distinct_equal_type_components
end RawChapter29LiteralBookWPhysicalOrbitTypeComponents
