import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows

/-- The literal retained rows active at every feasible value of the
same finite half-space body, including redundant zero rows. -/
def bookWPhysicalUniversalActive : Set D := {i | ∀ q : P, i ∈ A q}

local notation "U" => bookWPhysicalUniversalActive normal bound rows

theorem bookWPhysicalUniversalActive_subset (q : P) : U ⊆ A q :=
  fun _ hi => hi q

/-- The genuine minimum active label is attained on every nonempty
finite half-space body. Take a midpoint with a genuine slack witness
at each non-universally-tight row; exact support intersection ensures
previously removed rows never recur. No full-dimension premise. -/
theorem bookWPhysical_exists_principalActiveValue (hP : (P).Nonempty) : ∃ q : P, A q = U := by
  classical
  obtain ⟨q₀,hq₀⟩ := hP
  have hI (I : Finset D) : ∃ q : P, ∀ i ∈ I, i ∈ A q → i ∈ U := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨⟨q₀,hq₀⟩,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨q,hq⟩ := ih
      by_cases hu : i ∈ U
      · refine ⟨q,?_⟩
        intro j hj hja
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hu
        · exact hq j hj' hja
      · obtain ⟨r,hr⟩ := not_forall.mp (show ¬ ∀ r : P, i ∈ A r from hu)
        let t : τ := ⟨1/2,by norm_num,by norm_num⟩
        have hm : A (ell q r t) = A q ∩ A r :=
          bookWPhysicalSegmentActive_middle normal bound rows q r t (by norm_num [t]) (by norm_num [t])
        refine ⟨ell q r t,?_⟩
        intro j hj hja
        rw [hm] at hja
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact (hr hja.2).elim
        · exact hq j hj' hja.1
  obtain ⟨q,hq⟩ := hI Finset.univ
  exact ⟨q,Subset.antisymm (fun i hi => hq i (Finset.mem_univ i) hi)
    (bookWPhysicalUniversalActive_subset normal bound rows q)⟩

variable [Fintype K]
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "Yc" => bookWPhysicalOrbitActiveFace normal bound rows
local notation "s" => bookWPhysicalTranslatedMomentSection normal bound rows

theorem bookWPhysical_exists_principalOrbitPoint (hβ : Surjective β) (hP : (P).Nonempty) :
    ∃ x : Q, A (p hβ x) = U := by
  obtain ⟨q,hq⟩ := bookWPhysical_exists_principalActiveValue normal bound rows hP
  refine ⟨s hβ 0 q,?_⟩
  rwa [bookWPhysicalTranslatedMomentSection_rightInverse]

private theorem universal_face_eq_univ (hβ : Surjective β) : Yc hβ U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact bookWPhysicalUniversalActive_subset normal bound rows (p hβ x)

theorem bookWPhysicalPrincipalOrbitSupport_isOpen (hβ : Surjective β) : IsOpen (Y hβ U) := by
  let f : Yc hβ U → Q := Subtype.val
  have ho : IsOpen (Yc hβ U) := by
    rw [universal_face_eq_univ normal bound rows hβ]
    exact isOpen_univ
  have hpre : IsOpen (f ⁻¹' Y hβ U) :=
    bookWPhysicalOrbitSupport_relativeOpen normal bound rows hβ U
  have hsur : Surjective f := by
    intro x
    exact ⟨⟨x,bookWPhysicalUniversalActive_subset normal bound rows (p hβ x)⟩,rfl⟩
  have hr := ho.isOpenMap_subtype_val _ hpre
  rwa [image_preimage_eq _ hsur] at hr

theorem bookWPhysicalPrincipalOrbitSupport_dense (hβ : Surjective β) (hP : (P).Nonempty) :
    Dense (Y hβ U) := by
  rw [dense_iff_closure_eq,
    bookWPhysicalOrbitSupport_closure normal bound rows hβ U
      (bookWPhysical_exists_principalActiveValue normal bound rows hP)]
  exact universal_face_eq_univ normal bound rows hβ

#print axioms bookWPhysicalUniversalActive_subset
#print axioms bookWPhysical_exists_principalActiveValue
#print axioms bookWPhysical_exists_principalOrbitPoint
#print axioms bookWPhysicalPrincipalOrbitSupport_isOpen
#print axioms bookWPhysicalPrincipalOrbitSupport_dense
end CannasHarness.Chapter29LiteralBookWPhysicalPrincipalSupport
