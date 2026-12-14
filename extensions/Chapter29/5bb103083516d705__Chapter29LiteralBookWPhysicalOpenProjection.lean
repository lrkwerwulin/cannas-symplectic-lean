import CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "N" => (b).ker
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows

theorem bookWPhysicalFixedRotation_continuous (a : S) : Continuous (R a) := by
  apply Continuous.subtype_mk
  change Continuous (fun w : Z => bookWPhysicalRotation rows a w.val)
  apply continuous_pi
  intro i
  exact continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- A fixed physical phase is a homeomorphism of the very same
original zero set, with the actual inverse rotation. -/
def bookWPhysicalFixedRotationHomeo (a : S) : Z ≃ₜ Z where
  toFun := R a
  invFun := R (-a)
  left_inv w := by rw [← bookWPhysicalLevelRotation_add,neg_add_cancel,bookWPhysicalLevelRotation_zero]
  right_inv w := by rw [← bookWPhysicalLevelRotation_add,add_neg_cancel,bookWPhysicalLevelRotation_zero]
  continuous_toFun := bookWPhysicalFixedRotation_continuous normal bound rows a
  continuous_invFun := bookWPhysicalFixedRotation_continuous normal bound rows (-a)

theorem bookWPhysicalProject_saturation (U : Set Z) :
    πw ⁻¹' (πw '' U) = ⋃ n : N, R n.val '' U := by
  ext w
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨n,hn,hw⟩ := (bookWPhysicalProject_eq_iff normal bound rows w z).mp h.symm
    exact mem_iUnion.mpr ⟨⟨n,hn⟩,z,hz,hw⟩
  · intro h
    obtain ⟨n,z,hz,hw⟩ := mem_iUnion.mp h
    exact ⟨z,hz,((bookWPhysicalProject_eq_iff normal bound rows w z).mpr
      ⟨n.val,n.property,hw⟩).symm⟩

/-- The original orbit projection is open by actual kernel
saturations, not from any supplied smooth quotient. -/
theorem bookWPhysicalProject_isOpenQuotientMap : IsOpenQuotientMap πw := by
  refine ⟨bookWPhysicalProject_surjective normal bound rows,
    bookWPhysicalProject_continuous normal bound rows,?_⟩
  intro U hU
  have hπ : IsQuotientMap πw := isQuotientMap_quotient_mk'
  apply (hπ.isOpen_preimage (s := πw '' U)).mp
  rw [bookWPhysicalProject_saturation]
  exact isOpen_iUnion (fun n => (bookWPhysicalFixedRotationHomeo normal bound rows n.val).isOpenMap _ hU)

variable [Fintype K]
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- The actual fibre has its inherited topology from the original
orbit quotient, not from a phase-space replacement. -/
abbrev BookWPhysicalMomentFibre (hβ : Surjective β) (q : V) := {x : Q // μ hβ x = q}

abbrev BookWPhysicalLevelOver (hβ : Surjective β) (q : V) := {w : Z // μ hβ (πw w) = q}

def bookWPhysicalFibreProject (hβ : Surjective β) (q : V)
    (w : BookWPhysicalLevelOver normal bound rows hβ q) :
    BookWPhysicalMomentFibre normal bound rows hβ q :=
  ⟨πw w.val,w.property⟩

local notation "πq" => bookWPhysicalFibreProject normal bound rows

theorem bookWPhysicalFibreProject_isOpenQuotientMap (hβ : Surjective β) (q : V) :
    IsOpenQuotientMap (πq hβ q) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    obtain ⟨w,hw⟩ := bookWPhysicalProject_surjective normal bound rows y.val
    refine ⟨⟨w,?_⟩,Subtype.ext hw⟩
    rw [hw]
    exact y.property
  · exact ((bookWPhysicalProject_continuous normal bound rows).comp continuous_subtype_val).subtype_mk _
  · intro U hU
    obtain ⟨O,hO,hOU⟩ := IsInducing.subtypeVal.isOpen_iff.mp hU
    have hh : πq hβ q '' U = Subtype.val ⁻¹' (πw '' O) := by
      ext y
      constructor
      · rintro ⟨w,hw,he⟩
        change y.val ∈ πw '' O
        have hwo : w.val ∈ O := by rwa [← hOU] at hw
        exact ⟨w.val,hwo,congrArg Subtype.val he⟩
      · rintro ⟨w,hw,he⟩
        have hq : μ hβ (πw w) = q := he ▸ y.property
        refine ⟨⟨w,hq⟩,?_,Subtype.ext he⟩
        rw [← hOU]
        exact hw
    rw [hh]
    exact continuous_subtype_val.isOpen_preimage _
      ((bookWPhysicalProject_isOpenQuotientMap normal bound rows).isOpenMap _ hO)

#print axioms bookWPhysicalFixedRotation_continuous
#print axioms bookWPhysicalFixedRotationHomeo
#print axioms bookWPhysicalProject_saturation
#print axioms bookWPhysicalProject_isOpenQuotientMap
#print axioms bookWPhysicalFibreProject_isOpenQuotientMap
end CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
