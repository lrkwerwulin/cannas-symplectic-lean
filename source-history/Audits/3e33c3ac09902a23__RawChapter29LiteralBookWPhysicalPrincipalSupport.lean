import CannasHarness.Chapter29LiteralBookWPhysicalResidualKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookWPhysicalPrincipalSupport
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport
open CannasHarness.Chapter29LiteralBookWPhysicalPermanentAffineHull
open CannasHarness.Chapter29LiteralBookWPhysicalResidualKernel

section Literal
variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "V" => (E →L[ℝ] ℝ)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "U" => bookWPhysicalUniversalActive normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "R" => bookWPhysicalResidualRotation normal bound rows
local notation "N" => bookWPhysicalGlobalResidualKernel normal bound rows
local notation "B" => bookWPhysicalPermanentAffineEquations normal bound rows

theorem raw_actual_affine_hull_is_permanently_tight_intersection (hP : (P).Nonempty) :
    (affineSpan ℝ P : Set V) = {q | ∀ i ∈ U, q (n i) = bound i.val} :=
  bookWPhysical_affineSpan_eq_permanentEquations normal bound rows hP

theorem raw_actual_global_principal_locus_open_dense (hβ : Surjective β) (hP : (P).Nonempty) :
    IsOpen {x : Q | H hβ x = N hβ} ∧ Dense {x : Q | H hβ x = N hβ} := by
  have he : {x : Q | H hβ x = N hβ} = bookWPhysicalOrbitSupport normal bound rows hβ U :=
    Set.ext (bookWPhysicalStabilizer_eq_globalKernel_iff_principalSupport normal bound rows hβ hP)
  rw [he]
  exact ⟨bookWPhysicalPrincipalOrbitSupport_isOpen normal bound rows hβ,
    bookWPhysicalPrincipalOrbitSupport_dense normal bound rows hβ hP⟩

theorem raw_literal_effectivity_iff_nonempty_ambient_interior (hβ : Surjective β) (hP : (P).Nonempty) :
    (∀ t : T, (∀ x : Q, R hβ t x = x) → t = 0) ↔ (interior P).Nonempty :=
  bookWPhysicalResidualEffective_iff_ambientInterior_nonempty normal bound rows hβ hP
end Literal

section ActualRankOne
private def pairNormal (a : ℤ) (i : Fin 2) (_ : Unit) : ℤ := if i = 0 then a else 1
private def pairBound : Fin 2 → ℝ := fun _ => 0
private def pairRows : Finset (Fin 2) := Finset.univ
local notation "D" => ↥pairRows
local notation "E" => (Unit → ℝ)
local notation "V" => (E →L[ℝ] ℝ)
local notation "T" => (Unit → BookAddCircle)
local notation "P" => (fun a => bookWPhysicalHalfspace (pairNormal a) pairBound pairRows)
local notation "Q" => (fun a => BookWPhysicalOrbitQuotient (pairNormal a) pairBound pairRows)
local notation "Z" => (fun a => BookWPhysicalLevel (pairNormal a) pairBound pairRows)
local notation "β" => (fun a => bookWPhysicalRealNormal (pairNormal a) pairRows)
local notation "n" => (fun a => bookWPhysicalNormalRow (pairNormal a) pairRows)
local notation "A" => (fun a => bookWPhysicalExactActiveSet (pairNormal a) pairBound pairRows)
local notation "U" => (fun a => bookWPhysicalUniversalActive (pairNormal a) pairBound pairRows)
local notation "N" => (fun a => bookWPhysicalGlobalResidualKernel (pairNormal a) pairBound pairRows)
local notation "R" => (fun a => bookWPhysicalResidualRotation (pairNormal a) pairBound pairRows)

private def lower : D := ⟨0,Finset.mem_univ 0⟩
private def upper : D := ⟨1,Finset.mem_univ 1⟩

private theorem lower_real (a : ℤ) : n a lower = fun _ : Unit => (a : ℝ) := by
  funext u
  simp [bookWPhysicalNormalRow,pairNormal,lower]

private theorem nonlower_real (a : ℤ) (i : D) (hi : i.val ≠ 0) :
    n a i = fun _ : Unit => (1 : ℝ) := by
  funext u
  simp [bookWPhysicalNormalRow,pairNormal,hi]

private theorem upper_real (a : ℤ) : n a upper = fun _ : Unit => (1 : ℝ) :=
  nonlower_real a upper (by decide)

private theorem pairOnto (a : ℤ) : Surjective (β a) := by
  classical
  intro v
  refine ⟨v () • Pi.single upper (1 : ℝ),?_⟩
  rw [map_smul,bookWPhysicalRealNormal_single]
  calc
    _ = v () • (fun _ : Unit => (1 : ℝ)) := congrArg (fun z : E => v () • z) (upper_real a)
    _ = v := by
      funext k
      cases k
      exact mul_one _

private theorem hasZero (a : ℤ) : (0 : V) ∈ P a := by
  intro i
  exact le_rfl

private theorem body_nonempty (a : ℤ) : (P a).Nonempty := ⟨0,hasZero a⟩

private theorem upper_active_for_rankOnePoint (q : P (-1)) : upper ∈ A (-1) q := by
  have hl : q.val (n (-1) lower) ≤ 0 := q.property lower
  have hh : q.val (n (-1) upper) ≤ 0 := q.property upper
  have he : n (-1) lower = -(n (-1) upper) := by
    funext u
    norm_num [lower_real,upper_real]
  rw [he,map_neg] at hl
  change q.val (n (-1) upper) = 0
  linarith

private theorem true_point_body : P (-1) = ({0} : Set V) := by
  ext q
  constructor
  · intro hq
    have he : q (n (-1) upper) = 0 := upper_active_for_rankOnePoint ⟨q,hq⟩
    apply Set.mem_singleton_iff.mpr
    ext v
    have h : v () • n (-1) upper = v := by
      funext u
      cases u
      simp [upper_real]
    rw [← h,map_smul,he,smul_zero,zero_apply]
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    exact hasZero (-1)

/-- An actual nonempty rank-one singleton body carries the full
original residual group as kernel, not merely a missing free witness. -/
theorem raw_positiveRank_actual_singleton_all_phases_fix :
    P (-1) = ({0} : Set V) ∧ Nonempty (Q (-1)) ∧
      ∀ a : T, ∀ x : Q (-1), R (-1) (pairOnto (-1)) a x = x := by
  obtain ⟨x,_⟩ := bookWPhysical_exists_principalOrbitPoint (pairNormal (-1)) pairBound pairRows
    (pairOnto (-1)) (body_nonempty (-1))
  have hU : upper ∈ U (-1) := upper_active_for_rankOnePoint
  let C : Submodule ℝ E := Submodule.span ℝ (n (-1) '' U (-1))
  have hz : n (-1) upper ∈ C := Submodule.subset_span ⟨upper,hU,rfl⟩
  have ht : C = ⊤ := by
    apply top_unique
    intro v _
    have he : v () • n (-1) upper = v := by
      funext u
      cases u
      simp [upper_real]
    rw [← he]
    exact C.smul_mem _ hz
  have hNK : N (-1) (pairOnto (-1)) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨v,hv⟩ := literalBookStockPeriod_surjective Unit a
    change a ∈ (N (-1) (pairOnto (-1)) : Set T)
    rw [bookWPhysicalGlobalResidualKernel_eq_periodUniversalSpan (pairNormal (-1)) pairBound pairRows
      (pairOnto (-1)) (body_nonempty (-1))]
    refine ⟨v,?_,hv⟩
    change v ∈ C
    rw [ht]
    exact Submodule.mem_top
  refine ⟨true_point_body,⟨x⟩,fun a => (bookWPhysicalGlobalResidualKernel_mem_iff
    (pairNormal (-1)) pairBound pairRows (pairOnto (-1)) a).mp ?_⟩
  change a ∈ N (-1) (pairOnto (-1))
  rw [hNK]
  exact AddSubgroup.mem_top a

private def qminus : P 0 := ⟨(-1:ℝ) • ContinuousLinearMap.proj (),by
  intro i
  change (-1:ℝ) * (pairNormal 0 i.val () : ℝ) ≤ 0
  by_cases hi : i.val = 0 <;> norm_num [pairNormal,hi]⟩

/-- A genuinely permanently tight zero row forces one original
complex coordinate to vanish on the entire level, but does not
obstruct full dimensionality or effectivity of the actual action. -/
theorem raw_zero_row_still_effective_without_all_nonzero :
    (interior (P 0)).Nonempty ∧
      (∀ a : T, (∀ x : Q 0, R 0 (pairOnto 0) a x = x) → a = 0) ∧
      (∀ w : Z 0, w.val lower = 0) := by
  have hU : ∀ i ∈ U 0, n 0 i = 0 := by
    intro i hi
    by_cases h : i.val = 0
    · funext k
      simp [bookWPhysicalNormalRow, pairNormal,h]
    · have he : qminus.val (n 0 i) = 0 := hi qminus
      rw [nonlower_real 0 i h] at he
      change (-1:ℝ) * 1 = 0 at he
      norm_num at he
  have hI := (bookWPhysical_interior_nonempty_iff_universalNormals_zero
    (pairNormal 0) pairBound pairRows (body_nonempty 0)).mpr hU
  refine ⟨hI,(bookWPhysicalResidualEffective_iff_ambientInterior_nonempty
    (pairNormal 0) pairBound pairRows (pairOnto 0) (body_nonempty 0)).mpr hI,?_⟩
  intro w
  apply (bookWPhysicalQuotientMoment_project_active (pairNormal 0) pairBound pairRows
    (pairOnto 0) w lower).mp
  have he : n 0 lower = 0 := by
    rw [lower_real]
    funext k
    norm_num
  let f : V := bookWPhysicalQuotientMoment (pairNormal 0) pairBound pairRows (pairOnto 0)
    (bookWPhysicalProject (pairNormal 0) pairBound pairRows w)
  change f (n 0 lower) = 0
  exact (congrArg (fun v : E => f v) he).trans (map_zero f)
end ActualRankOne

#print axioms raw_actual_affine_hull_is_permanently_tight_intersection
#print axioms raw_actual_global_principal_locus_open_dense
#print axioms raw_literal_effectivity_iff_nonempty_ambient_interior
#print axioms raw_positiveRank_actual_singleton_all_phases_fix
#print axioms raw_zero_row_still_effective_without_all_nonzero
end RawChapter29LiteralBookWPhysicalPrincipalSupport
