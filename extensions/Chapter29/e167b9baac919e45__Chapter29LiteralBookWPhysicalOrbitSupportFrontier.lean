import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A₀" => bookWPhysicalExactActiveSet normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "Stab" => bookWPhysicalResidualStabilizer normal bound rows
local notation "S" => bookWPhysicalBaseSupport normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "Yc" => bookWPhysicalOrbitActiveFace normal bound rows

/-- The actual stratum is relatively open in its support face:
on top of the retained equalities, it is exactly the finitely
many other strict inequalities. -/
theorem bookWPhysicalOrbitSupport_relativeOpen (hβ : Surjective β) (A : Set D) :
    IsOpen {x : Yc hβ A | x.val ∈ Y hβ A} := by
  have he : {x : Yc hβ A | x.val ∈ Y hβ A} =
      ⋂ i : {j : D // j ∉ A},
        {x : Yc hβ A | μ hβ x.val (n i.val) < bound i.val.val} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx i
      change A₀ (p hβ x.val) = A at hx
      have hn : i.val ∉ A₀ (p hβ x.val) := by
        rw [hx]
        exact i.property
      exact lt_of_le_of_ne ((p hβ x.val).property i.val) hn
    · intro hx
      change A₀ (p hβ x.val) = A
      refine Set.Subset.antisymm ?_ x.property
      intro i hi
      by_contra h
      have ht : μ hβ x.val (n i) < bound i.val := hx ⟨i,h⟩
      exact ht.ne hi
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ (n i.val)).continuous.comp
    ((bookWPhysicalQuotientMoment_continuous normal bound rows hβ).comp continuous_subtype_val))
    continuous_const

theorem bookWPhysicalOrbitSupport_relativeDense (hβ : Surjective β) (A : Set D) (hA : (S A).Nonempty) :
    Dense {x : Yc hβ A | x.val ∈ Y hβ A} := by
  intro x
  rw [closure_subtype]
  have he : (Subtype.val : Yc hβ A → Q) '' {z : Yc hβ A | z.val ∈ Y hβ A} = Y hβ A := by
    ext z
    constructor
    · rintro ⟨u,hu,hez⟩
      rw [← hez]
      exact hu
    · intro hn
      exact ⟨⟨z,bookWPhysicalOrbitSupport_subset_activeFace normal bound rows hβ A hn⟩,hn,rfl⟩
  rw [he,bookWPhysicalOrbitSupport_closure normal bound rows hβ A hA]
  exact x.property

theorem bookWPhysicalOrbitSupport_frontier_union (hβ : Surjective β) (A : Set D) (hA : (S A).Nonempty) :
    closure (Y hβ A) = ⋃ C : Set D, ⋃ (_ : A ⊆ C), Y hβ C := by
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ A hA]
  ext x
  constructor
  · intro hx
    change A ⊆ A₀ (p hβ x) at hx
    exact mem_iUnion.mpr ⟨A₀ (p hβ x),mem_iUnion.mpr ⟨hx,rfl⟩⟩
  · intro hx
    obtain ⟨B,hB⟩ := mem_iUnion.mp hx
    obtain ⟨hi,hv⟩ := mem_iUnion.mp hB
    change A₀ (p hβ x) = B at hv
    change A ⊆ A₀ (p hβ x)
    rwa [hv]

/-- Exact incidence of attained original strata: not a statement
that the stabilizer subgroup alone remembers the face. -/
theorem bookWPhysicalOrbitSupport_frontier_incidence
    (hβ : Surjective β) (A B : Set D) (hA : (S A).Nonempty) (hB : (Y hβ B).Nonempty) :
    Y hβ B ⊆ closure (Y hβ A) ↔ A ⊆ B := by
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ A hA]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hB
    have hx' := h hx
    change A₀ (p hβ x) = B at hx
    change A ⊆ A₀ (p hβ x) at hx'
    rwa [hx] at hx'
  · intro h x hx
    change A₀ (p hβ x) = B at hx
    change A ⊆ A₀ (p hβ x)
    rwa [hx]

theorem bookWPhysicalOrbitSupport_stabilizer_monotone
    (hβ : Surjective β) (A : Set D) (x y : Q)
    (hx : x ∈ Y hβ A) (hy : y ∈ closure (Y hβ A)) : Stab hβ x ≤ Stab hβ y := by
  have hx' : A₀ (p hβ x) = A := hx
  have hA : (S A).Nonempty := ⟨p hβ x,hx'⟩
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ A hA] at hy
  have hy' : A ⊆ A₀ (p hβ y) := hy
  have hh (z : Q) : H (A₀ (p hβ z)) = Stab hβ z := by
    rw [bookWPhysicalResidualStabilizer_eq_active]
    exact bookWPhysicalRegionPhaseGroup_eq_actual normal bound rows _ _
      (bookWPhysicalExactActiveSet_pattern normal bound rows (p hβ z))
  rw [← hh x,← hh y,hx']
  exact bookWPhysicalRegionPhaseGroup_mono normal rows hy'

#print axioms bookWPhysicalOrbitSupport_relativeOpen
#print axioms bookWPhysicalOrbitSupport_relativeDense
#print axioms bookWPhysicalOrbitSupport_frontier_union
#print axioms bookWPhysicalOrbitSupport_frontier_incidence
#print axioms bookWPhysicalOrbitSupport_stabilizer_monotone
end CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportFrontier
