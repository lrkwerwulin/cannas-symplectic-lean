import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportPaths
import CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOrbitTypeComponents
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportPaths
open CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "Yc" => bookWPhysicalOrbitActiveFace normal bound rows

/-- The actual orbit-type set for the abelian residual torus:
the *entire* stabilizer is equal to J. This is not its fixed locus
with larger stabilizers also allowed. -/
def bookWPhysicalOrbitTypeLocus (hβ : Surjective β) (J : AddSubgroup T) : Set Q :=
  {x | H hβ x = J}

local notation "L" => bookWPhysicalOrbitTypeLocus normal bound rows

def bookWPhysicalOrbitTypePiece (hβ : Surjective β) (J : AddSubgroup T) (B : Set D) :
    Set (L hβ J) := (Subtype.val : L hβ J → Q) ⁻¹' Y hβ B

local notation "Z" => bookWPhysicalOrbitTypePiece normal bound rows

private theorem support_subset_orbitType (hβ : Surjective β) (J : AddSubgroup T) (B : Set D)
    (x : L hβ J) (hx : x ∈ Z hβ J B) :
    Y hβ B ⊆ L hβ J := by
  intro y hy
  change H hβ y = J
  change A (p hβ x.val) = B at hx
  change A (p hβ y) = B at hy
  exact (bookWPhysicalFullStabilizer_eq_of_same_actualSupport normal bound rows hβ
    y x.val (hy.trans hx.symm)).trans x.property

/-- In an exact full-stabilizer locus, the closure mask of an
attained piece contains no further original support. -/
theorem bookWPhysicalOrbitTypePiece_eq_retainedFace (hβ : Surjective β)
    (J : AddSubgroup T) (B : Set D) (hB : (Z hβ J B).Nonempty) :
    Z hβ J B = (Subtype.val : L hβ J → Q) ⁻¹' Yc hβ B := by
  obtain ⟨x,hx⟩ := hB
  ext y
  change A (p hβ y.val) = B ↔ B ⊆ A (p hβ y.val)
  refine ⟨fun h => h.ge,?_⟩
  intro hy
  change A (p hβ x.val) = B at hx
  have he : A (p hβ x.val) ⊆ A (p hβ y.val) := by rwa [hx]
  have hxJ : H hβ x.val = J := x.property
  have hyJ : H hβ y.val = J := y.property
  exact ((bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace normal bound rows
    hβ y.val x.val (p hβ y.val) Subset.rfl he).mp (hyJ.trans hxJ.symm)).trans hx

theorem bookWPhysicalOrbitTypePiece_isClosed (hβ : Surjective β)
    (J : AddSubgroup T) (B : Set D) : IsClosed (Z hβ J B) := by
  by_cases hB : (Z hβ J B).Nonempty
  · rw [bookWPhysicalOrbitTypePiece_eq_retainedFace normal bound rows hβ J B hB]
    exact (bookWPhysicalOrbitActiveFace_isClosed normal bound rows hβ B).preimage continuous_subtype_val
  · rw [Set.not_nonempty_iff_eq_empty.mp hB]
    exact isClosed_empty

theorem bookWPhysicalOrbitTypePiece_isClopen (hβ : Surjective β)
    (J : AddSubgroup T) (B : Set D) : IsClopen (Z hβ J B) := by
  have he : (Z hβ J B)ᶜ = ⋃ C : {C : Set D // C ≠ B}, Z hβ J C.val := by
    ext x
    rw [mem_iUnion]
    change (A (p hβ x.val) ≠ B) ↔ ∃ C : {C : Set D // C ≠ B}, A (p hβ x.val) = C.val
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨C,h⟩ hy => C.property (h.symm.trans hy)⟩
  refine ⟨bookWPhysicalOrbitTypePiece_isClosed normal bound rows hβ J B,isClosed_compl_iff.mp ?_⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun C =>
    bookWPhysicalOrbitTypePiece_isClosed normal bound rows hβ J C.val

theorem bookWPhysicalOrbitTypePiece_isPathConnected (hβ : Surjective β)
    (J : AddSubgroup T) (B : Set D) (hB : (Z hβ J B).Nonempty) :
    IsPathConnected (Z hβ J B) := by
  obtain ⟨x,hx⟩ := hB
  exact (bookWPhysicalOrbitSupport_isPathConnected normal bound rows hβ B
    ⟨x.val,hx⟩).preimage_coe (support_subset_orbitType normal bound rows hβ J B x hx)

/-- In the inherited subtype topology of a genuine exact-isotropy
locus the connected and path components coincide with the actual
support piece through the point, without an independent-normal
or compactness assumption. -/
theorem bookWPhysicalOrbitType_connectedComponent (hβ : Surjective β)
    (J : AddSubgroup T) (x : L hβ J) :
    connectedComponent x = Z hβ J (A (p hβ x.val)) := by
  have hx : x ∈ Z hβ J (A (p hβ x.val)) := rfl
  exact Subset.antisymm ((bookWPhysicalOrbitTypePiece_isClopen normal bound rows hβ J _).connectedComponent_subset hx)
    ((bookWPhysicalOrbitTypePiece_isPathConnected normal bound rows hβ J _ ⟨x,hx⟩).isConnected.subset_connectedComponent hx)

theorem bookWPhysicalOrbitType_pathComponent (hβ : Surjective β)
    (J : AddSubgroup T) (x : L hβ J) :
    pathComponent x = Z hβ J (A (p hβ x.val)) := by
  have hx : x ∈ Z hβ J (A (p hβ x.val)) := rfl
  exact Subset.antisymm ((pathComponent_subset_component x).trans
    (bookWPhysicalOrbitType_connectedComponent normal bound rows hβ J x).le)
    ((bookWPhysicalOrbitTypePiece_isPathConnected normal bound rows hβ J _ ⟨x,hx⟩).subset_pathComponent hx)

/-- The same component equality as a literal subset of the original
author-coordinate quotient, not merely an isomorphic model. -/
theorem bookWPhysicalOrbitType_connectedComponentIn (hβ : Surjective β)
    (J : AddSubgroup T) (x : Q) (hx : x ∈ L hβ J) :
    connectedComponentIn (L hβ J) x = Y hβ (A (p hβ x)) := by
  rw [connectedComponentIn_eq_image hx,
    bookWPhysicalOrbitType_connectedComponent normal bound rows hβ J ⟨x,hx⟩]
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv
  · intro hy
    have hZ : (⟨x,hx⟩ : L hβ J) ∈ Z hβ J (A (p hβ x)) := rfl
    have hL := support_subset_orbitType normal bound rows hβ J _ ⟨x,hx⟩ hZ hy
    exact ⟨⟨y,hL⟩,hy,rfl⟩

theorem bookWPhysicalOrbitType_pathComponentIn (hβ : Surjective β)
    (J : AddSubgroup T) (x : Q) (hx : x ∈ L hβ J) :
    pathComponentIn (L hβ J) x = Y hβ (A (p hβ x)) := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have hxy : JoinedIn (L hβ J) x y := hy
    rw [← bookWPhysicalOrbitType_connectedComponentIn normal bound rows hβ J x hx,
      connectedComponentIn_eq_image hx]
    exact ⟨⟨y,hxy.target_mem⟩,pathComponent_subset_component
      (⟨x,hx⟩ : L hβ J) hxy.joined_subtype,rfl⟩
  · have hZ : (⟨x,hx⟩ : L hβ J) ∈ Z hβ J (A (p hβ x)) := rfl
    exact (bookWPhysicalOrbitSupport_isPathConnected normal bound rows hβ _
      ⟨x,rfl⟩).subset_pathComponentIn rfl
      (support_subset_orbitType normal bound rows hβ J _ ⟨x,hx⟩ hZ)

#print axioms bookWPhysicalOrbitTypePiece_eq_retainedFace
#print axioms bookWPhysicalOrbitTypePiece_isClosed
#print axioms bookWPhysicalOrbitTypePiece_isClopen
#print axioms bookWPhysicalOrbitTypePiece_isPathConnected
#print axioms bookWPhysicalOrbitType_connectedComponent
#print axioms bookWPhysicalOrbitType_pathComponent
#print axioms bookWPhysicalOrbitType_connectedComponentIn
#print axioms bookWPhysicalOrbitType_pathComponentIn
end CannasHarness.Chapter29LiteralBookWPhysicalOrbitTypeComponents
