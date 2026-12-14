import CannasHarness.Chapter29LiteralBookWPhysicalJointPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2050000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveExtension
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "H" => literalBookActivePhaseSubgroup normal bound rows

/-- Equality with the actual active rows, not a subset or a
supplied stabilizer. The complement is the true nonzero support. -/
def bookWPhysicalActivePattern (A : Set D) (q : (K → ℝ) → ℝ) : Prop :=
  ∀ i : D, q (n i) = bound i.val ↔ i ∈ A

local notation "AP" => bookWPhysicalActivePattern normal bound rows

def bookWPhysicalSupportedPhases (A : Set D) : AddSubgroup S where
  carrier := {a | ∀ i ∉ A, a i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a c ha hc i hi
    change a i + c i = 0
    rw [ha i hi,hc i hi,add_zero]
  neg_mem' := by
    intro a ha i hi
    change -(a i) = 0
    rw [ha i hi,neg_zero]

/-- The same signed normal group for every actual moment with this
active pattern: all inactive phases must be the identity. -/
def bookWPhysicalRegionPhaseGroup (A : Set D) : AddSubgroup T :=
  (bookWPhysicalSupportedPhases rows A).map b

local notation "Hₐ" => bookWPhysicalRegionPhaseGroup normal rows

theorem bookWPhysicalRegionPhaseGroup_eq_actual (A : Set D) (q : (K → ℝ) → ℝ)
    (hq : AP A q) : Hₐ A = H q := by
  ext t
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨v,hv⟩ := bookWPhysicalActiveExtension_exists_of_support normal bound rows q a
      (fun i hi => ha i (fun hz => hi ((hq i).mpr hz)))
    exact ⟨v,(bookWPhysicalActiveExtension_normal normal bound rows q v).symm.trans (congrArg b hv)⟩
  · rintro ⟨v,rfl⟩
    refine ⟨bookWPhysicalActiveExtension normal bound rows q v,?_,
      bookWPhysicalActiveExtension_normal normal bound rows q v⟩
    intro i hi
    exact bookWPhysicalActiveExtension_inactive normal bound rows q v i
      (fun h => hi ((hq i).mp h))

variable [Fintype K]
local notation "P" => bookWPhysicalHalfspace normal bound rows

/-- Actual region of the physical moment body with exactly these
active equalities, using its inherited topology. It can be empty. -/
abbrev BookWPhysicalActiveRegion (A : Set D) := {q : P // AP A q.val}

/-- Corresponding actual orbit points, with the topology inherited
from the original quotient, not from a chosen product. -/
abbrev BookWPhysicalActiveStratum (hβ : Surjective β) (A : Set D) :=
  {x : Q // AP A (μ hβ x)}

/-- The actual zero-level representatives over the same region. -/
abbrev BookWPhysicalActiveRepresentatives (hβ : Surjective β) (A : Set D) :=
  {w : Z // AP A (μ hβ (πw w))}

local notation "Pₐ" => BookWPhysicalActiveRegion normal bound rows
local notation "Yₐ" => BookWPhysicalActiveStratum normal bound rows
local notation "Zₐ" => BookWPhysicalActiveRepresentatives normal bound rows

def bookWPhysicalActiveStratumMoment (hβ : Surjective β) (A : Set D) (x : Yₐ hβ A) : Pₐ A :=
  ⟨⟨μ hβ x.val,bookWPhysicalQuotientMoment_mem normal bound rows hβ x.val⟩,x.property⟩

local notation "pₐ" => bookWPhysicalActiveStratumMoment normal bound rows

theorem bookWPhysicalActiveStratumMoment_continuous (hβ : Surjective β) (A : Set D) :
    Continuous (pₐ hβ A) :=
  (((bookWPhysicalQuotientMoment_continuous normal bound rows hβ).comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

def bookWPhysicalActiveProject (hβ : Surjective β) (A : Set D) (w : Zₐ hβ A) : Yₐ hβ A :=
  ⟨πw w.val,w.property⟩

local notation "πₐ" => bookWPhysicalActiveProject normal bound rows

/-- The restriction of the original open quotient to this
particular whole support stratum is still an open quotient. -/
theorem bookWPhysicalActiveProject_isOpenQuotientMap (hβ : Surjective β) (A : Set D) :
    IsOpenQuotientMap (πₐ hβ A) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨w,hw⟩ := bookWPhysicalProject_surjective normal bound rows x.val
    refine ⟨⟨w,?_⟩,Subtype.ext hw⟩
    rw [hw]
    exact x.property
  · exact ((bookWPhysicalProject_continuous normal bound rows).comp continuous_subtype_val).subtype_mk _
  · intro U hU
    obtain ⟨O,hO,hOU⟩ := IsInducing.subtypeVal.isOpen_iff.mp hU
    have hh : πₐ hβ A '' U = Subtype.val ⁻¹' (πw '' O) := by
      ext y
      constructor
      · rintro ⟨w,hw,he⟩
        change y.val ∈ πw '' O
        have hwo : w.val ∈ O := by rwa [← hOU] at hw
        exact ⟨w.val,hwo,congrArg Subtype.val he⟩
      · rintro ⟨w,hw,he⟩
        have hq : AP A (μ hβ (πw w)) := he ▸ y.property
        refine ⟨⟨w,hq⟩,?_,Subtype.ext he⟩
        rw [← hOU]
        exact hw
    rw [hh]
    exact continuous_subtype_val.isOpen_preimage _
      ((bookWPhysicalProject_isOpenQuotientMap normal bound rows).isOpenMap _ hO)

theorem bookWPhysicalActivePoint_stabilizer (hβ : Surjective β) (A : Set D) (x : Yₐ hβ A) :
    bookWPhysicalResidualStabilizer normal bound rows hβ x.val = Hₐ A := by
  rw [bookWPhysicalResidualStabilizer_eq_active]
  exact (bookWPhysicalRegionPhaseGroup_eq_actual normal bound rows A (μ hβ x.val) x.property).symm

theorem bookWPhysicalActiveRepresentative_zero_iff (hβ : Surjective β) (A : Set D)
    (w : Zₐ hβ A) (i : D) : w.val.val i = 0 ↔ i ∈ A :=
  (bookWPhysicalQuotientMoment_project_active normal bound rows hβ w.val i).symm.trans (w.property i)

#print axioms bookWPhysicalRegionPhaseGroup_eq_actual
#print axioms bookWPhysicalActiveStratumMoment_continuous
#print axioms bookWPhysicalActiveProject_isOpenQuotientMap
#print axioms bookWPhysicalActivePoint_stabilizer
#print axioms bookWPhysicalActiveRepresentative_zero_iff
end CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
