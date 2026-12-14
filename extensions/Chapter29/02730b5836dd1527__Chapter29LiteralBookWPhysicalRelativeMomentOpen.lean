import CannasHarness.Chapter29LiteralBookWPhysicalJointPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows

/-- The original moment into its actual relative half-space
space, with exactly the same signed row readout. -/
def bookWPhysicalRelativeMoment (hβ : Surjective β) (x : Q) : P :=
  ⟨μ hβ x,bookWPhysicalQuotientMoment_mem normal bound rows hβ x⟩

local notation "p" => bookWPhysicalRelativeMoment normal bound rows

theorem bookWPhysicalRelativeMoment_continuous (hβ : Surjective β) : Continuous (p hβ) :=
  (bookWPhysicalQuotientMoment_continuous normal bound rows hβ).subtype_mk _

/-- A translated physical positive section, defined over the whole
actual body including the loci of vanishing slots. -/
def bookWPhysicalTranslatedMomentSection (hβ : Surjective β) (a : T) (q : P) : Q :=
  res hβ a (πw (σ q))

local notation "s" => bookWPhysicalTranslatedMomentSection normal bound rows

theorem bookWPhysicalTranslatedMomentSection_rightInverse (hβ : Surjective β) (a : T) :
    RightInverse (s hβ a) (p hβ) := by
  intro q
  apply Subtype.ext
  change μ hβ (res hβ a (πw (σ q))) = q.val
  rw [bookWPhysicalResidual_moment,bookWPhysicalPositiveLevel_moment]

theorem bookWPhysicalTranslatedMomentSection_continuous (hβ : Surjective β) (a : T) :
    Continuous (s hβ a) := by
  have hp : Continuous (fun q : P => πw (σ q)) :=
    (bookWPhysicalProject_continuous normal bound rows).comp
      (bookWPhysicalPositiveLevel_continuous normal bound rows)
  exact (bookWPhysicalResidual_joint_continuous normal bound rows hβ).comp
    (continuous_const.prodMk hp)

/-- A global section through each actual point, not merely one
canonical section at one representative of each orbit. No chart
or choice of phases across varying supports is assumed. -/
theorem bookWPhysicalTranslatedMomentSection_through (hβ : Surjective β) (x : Q) :
    ∃ a : T, s hβ a (p hβ x) = x := by
  let z := πw (σ (p hβ x))
  have hz : μ hβ x = μ hβ z :=
    (bookWPhysicalPositiveLevel_moment normal bound rows hβ (p hβ x)).symm
  have hx : x ∈ (μ hβ) ⁻¹' {μ hβ z} := hz
  rw [bookWPhysicalMoment_fiber_residual_orbit normal bound rows hβ z] at hx
  exact hx

/-- Literal open-image formula; the preimages on the right are
taken along actual phase-translated sections. -/
theorem bookWPhysicalRelativeMoment_image (hβ : Surjective β) (U : Set Q) :
    p hβ '' U = ⋃ a : T, (s hβ a) ⁻¹' U := by
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha⟩ := bookWPhysicalTranslatedMomentSection_through normal bound rows hβ x
    apply mem_iUnion.mpr
    refine ⟨a,?_⟩
    change s hβ a (p hβ x) ∈ U
    rwa [ha]
  · intro hq
    obtain ⟨a,ha⟩ := mem_iUnion.mp hq
    exact ⟨s hβ a q,ha,bookWPhysicalTranslatedMomentSection_rightInverse normal bound rows hβ a q⟩

theorem bookWPhysicalRelativeMoment_isOpenQuotientMap (hβ : Surjective β) : IsOpenQuotientMap (p hβ) := by
  refine ⟨(bookWPhysicalTranslatedMomentSection_rightInverse normal bound rows hβ 0).surjective,
    bookWPhysicalRelativeMoment_continuous normal bound rows hβ,?_⟩
  intro U hU
  rw [bookWPhysicalRelativeMoment_image]
  exact isOpen_iUnion (fun a => hU.preimage (bookWPhysicalTranslatedMomentSection_continuous normal bound rows hβ a))

/-- The same physical orbit projection commutes with relative
closure of every base subset, including noncompact faces. -/
theorem bookWPhysicalRelativeMoment_preimage_closure (hβ : Surjective β) (S : Set P) :
    p hβ ⁻¹' closure S = closure (p hβ ⁻¹' S) := by
  let ho := bookWPhysicalRelativeMoment_isOpenQuotientMap normal bound rows hβ
  exact ho.isOpenMap.preimage_closure_eq_closure_preimage ho.continuous S

#print axioms bookWPhysicalRelativeMoment_continuous
#print axioms bookWPhysicalTranslatedMomentSection_rightInverse
#print axioms bookWPhysicalTranslatedMomentSection_continuous
#print axioms bookWPhysicalTranslatedMomentSection_through
#print axioms bookWPhysicalRelativeMoment_image
#print axioms bookWPhysicalRelativeMoment_isOpenQuotientMap
#print axioms bookWPhysicalRelativeMoment_preimage_closure
end CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
